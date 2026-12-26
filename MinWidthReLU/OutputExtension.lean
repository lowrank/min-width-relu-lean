module

public import MinWidthReLU.Threshold

@[expose] public section

namespace MinWidthReLU

open Metric

private abbrev CarriesScalar (d k w : ℕ) (K : Set (E d)) (f : E d → E k) (u : E d → ℝ) :=
  ∃ (j : ℕ) (g : E d → E j) (_ : IsHidden relu w d j g)
    (A : E j →ᵃ[ℝ] E k) (v : E j →ᵃ[ℝ] ℝ), ∀ x ∈ K, A (g x) = f x ∧ v (g x) = u x

/-- Compute the next hidden layer and pass a nonnegative scalar in one extra coordinate. -/
private theorem carry_layer {d k l w : ℕ} {K : Set (E d)} {u : E d → ℝ} {f : E d → E k}
    (hf : CarriesScalar d k (w + 1) K f u) (hu : ∀ x ∈ K, 0 ≤ u x)
    (hl : l ≤ w) (T : E k →ᵃ[ℝ] E l) :
    CarriesScalar d l (w + 1) K (fun x => coordwise relu (T (f x))) u := by
  obtain ⟨j, g, hg, A, v, hv⟩ := hf
  let B : E j →ᵃ[ℝ] E (l + 1) := affOf fun i => Fin.addCases
    (fun t => ((coordA t).comp T).comp A) (fun _ => v) i
  let P : E (l + 1) →ᵃ[ℝ] E l := affOf fun t => coordA (Fin.castAdd 1 t)
  refine ⟨l+1, _, .next hg (by omega) B, P, coordA (Fin.natAdd l 0), fun x hx => ⟨?_, ?_⟩⟩
  · ext i
    change relu (B (g x) (Fin.castAdd 1 i)) = relu (T (f x) i)
    simp [B, affOf_apply, (hv x hx).1, coordA_apply]
  · change relu (B (g x) (Fin.natAdd l 0)) = u x
    simp [B, affOf_apply, (hv x hx).2, relu_of_nonneg (hu x hx)]

private theorem carry_network {d r w : ℕ} {K : Set (E d)} {u : E d → ℝ}
    (hstart : CarriesScalar d d (w + 1) K id u) (hu : ∀ x ∈ K, 0 ≤ u x)
    {F : E d → E r} (hF : IsNetwork relu w F) : CarriesScalar d r (w+1) K F u := by
  obtain ⟨k, g, A, hg, rfl⟩ := hF
  have h : CarriesScalar d k (w+1) K g u := by
    clear A
    induction hg with
    | first hk B => exact carry_layer hstart hu hk B
    | next _ hl B ih => exact carry_layer ih hu hl B
  obtain ⟨j, G, hG, D, v, h⟩ := h
  exact ⟨j, G, hG, A.comp D, v, fun x hx => ⟨congrArg A (h x hx).1, (h x hx).2⟩⟩

/-- Preserve the input and an approximation to a scalar output, then run the old
network with the scalar in an extra neuron. -/
theorem IsUniversalWidth.add_output {d r w : ℕ} (hU : IsUniversalWidth relu d r w)
    (hd : 1 ≤ d) (hdw : d ≤ w) : IsUniversalWidth relu d (r + 1) (w + 1) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro K hK f hf ε hε
  let P : E (r+1) →ᵃ[ℝ] E r := affOf fun j => coordA (Fin.castAdd 1 j)
  let u : C(K, ℝ) := ⟨fun x => f x (Fin.natAdd r 0),
    ((EuclideanSpace.proj (Fin.natAdd r 0)).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp hf))⟩
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq hK.isClosed u
  let V : E d → E 1 := fun x => WithLp.toLp 2 (fun _ => v x)
  have hV : Continuous V := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => v.continuous)
  have hvK (x) (hx : x ∈ K) : V x 0 = f x (Fin.natAdd r 0) :=
    congrArg (fun a : C(K, ℝ) => a ⟨x, hx⟩) hv
  obtain ⟨b, hb, hKb⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let δ : ℝ := ε / (8 * ((r : ℝ) + 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Y, ⟨g, hg, D, T, hDT⟩, hY⟩ := exists_carries_near hV hb hδ
  obtain ⟨C, hC⟩ := exists_coord_bound (hK.image
    ((AffineMap.continuous_of_finiteDimensional T).comp (hg.continuous continuous_relu)))
  let val : E d → ℝ := fun x => T (g x) 0 + C
  have hval (x) (hx : x ∈ K) : 0 ≤ val x := hC _ ⟨x, hx, rfl⟩ 0
  have hstart : CarriesScalar d d (w+1) K id val := by
    exact ⟨_, g, hg.mono (by omega), D, (coordA 0).comp T + AffineMap.const ℝ _ C,
      fun x hx => ⟨(hDT x (hKb hx)).1, rfl⟩⟩
  obtain ⟨F, hF, herr⟩ := hU K hK (fun x => P (f x))
    ((AffineMap.continuous_of_finiteDimensional P).comp_continuousOn hf) δ hδ
  obtain ⟨j, G, hG, A, s, hs⟩ := carry_network hstart hval hF
  let B : E j →ᵃ[ℝ] E (r+1) := affOf fun i => Fin.addCases
    (fun t => (coordA t).comp A) (fun _ => s - AffineMap.const ℝ _ C) i
  refine ⟨fun x => B (G x), ⟨_, G, B, hG, rfl⟩, fun x hx => ?_⟩
  apply (norm_le_of_coord (a := 4*δ) (by positivity) ?_).trans_lt
  · dsimp [δ]
    push_cast
    field_simp
    linarith
  · intro i
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · have he := (abs_coord_le (F x - P (f x)) t).trans_lt (herr x hx)
      rw [PiLp.sub_apply] at he ⊢
      simpa [B, affOf_apply, coordA_apply, (hs x hx).1, P] using
        (he.le.trans (by linarith : δ ≤ 4 * δ))
    · have ht : t = 0 := Subsingleton.elim _ _
      subst t
      rw [PiLp.sub_apply]
      simp only [B, affOf_apply, Fin.addCases_right]
      change |s (G x) - C - f x (Fin.natAdd r 0)| ≤ 4*δ
      rw [(hs x hx).2, show val x = T (g x) 0 + C from rfl, add_sub_cancel_right,
        (hDT x (hKb hx)).2, ← hvK x hx]
      exact hY x (hKb hx) 0

private theorem not_universal_zero {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ¬ IsUniversalWidth relu d r 0 := by
  let v : E d := WithLp.toLp 2 (fun _ => 1)
  let f : E d → E r := fun x => WithLp.toLp 2 (fun _ => x ⟨0,hd⟩)
  have hf : Continuous f := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => (EuclideanSpace.proj (⟨0,hd⟩ : Fin d)).continuous)
  intro hU
  obtain ⟨F, hF, herr⟩ := hU ({0,v} : Set (E d)) ((Set.finite_singleton v).insert (0 : E d)).isCompact
    f hf.continuousOn (1/3) (by norm_num)
  obtain ⟨k,g,A,hg,rfl⟩ := hF
  have hk : k ≤ 0 := by
    cases hg with
    | first h _ => exact h
    | next _ h _ => exact h
  have ek : k = 0 := by omega
  subst k
  have eg : g 0 = g v := Subsingleton.elim _ _
  let j : Fin r := ⟨0,hr⟩
  have h₀ := (abs_coord_le (A (g 0) - f 0) j).trans_lt (herr 0 (by simp))
  have h₁ := (abs_coord_le (A (g v) - f v) j).trans_lt (herr v (by simp))
  change |A (g 0) j - 0| < 1/3 at h₀
  change |A (g v) j - 1| < 1/3 at h₁
  rw [eg, abs_lt] at h₀
  rw [abs_lt] at h₁
  linarith [h₀.2, h₁.1]

/-- Adding a positive output increases the minimum width by at most one. -/
theorem minWidth_add_output {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    minWidth relu d (r+1) ≤ minWidth relu d r + 1 := by
  classical
  have hex : ∃ w, IsUniversalWidth relu d r w := ⟨d+r, isUniversalWidth_relu hd⟩
  let w := Nat.find hex
  have hU : IsUniversalWidth relu d r w := Nat.find_spec hex
  have hw : minWidth relu d r = (w : ℕ∞) := by
    exact le_antisymm (minWidth_le hU)
      (le_iInf₂ fun v hv => ENat.natCast_le_natCast.mpr (Nat.find_min' hex hv))
  have hdw : d ≤ w := by
    by_cases h : 2 ≤ d
    · have hlo := lower_bound d r h hr relu continuous_relu (Or.inl monotone_relu)
      rw [hw, ENat.natCast_le_natCast] at hlo
      omega
    · have hpos : w ≠ 0 := fun e => not_universal_zero hd hr (e ▸ hU)
      omega
  rw [hw]
  exact minWidth_le (hU.add_output hd hdw)


end MinWidthReLU
