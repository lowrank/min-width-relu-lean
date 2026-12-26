module

public import MinWidthReLU.Threshold

@[expose] public section

namespace MinWidthReLU

open Metric

/-- Composing two networks merges the adjacent affine maps and preserves a common width. -/
theorem IsNetwork.comp {σ : ℝ → ℝ} {d q p w : ℕ} {F : E d → E q} {G : E q → E p}
    (hG : IsNetwork σ w G) (hF : IsNetwork σ w F) : IsNetwork σ w (G ∘ F) := by
  obtain ⟨k, f, A, hf, rfl⟩ := hF
  obtain ⟨l, g, B, hg, rfl⟩ := hG
  refine ⟨l, _, B, ?_, rfl⟩
  change IsHidden σ w d l (fun x => g (A (f x)))
  clear B
  induction hg with
  | first hl T => exact .next hf hl (T.comp A)
  | next _ hl T ih => exact .next ih hl T

/-- A compact image of an embedding whose first coordinates approximate the target.
The last clause is the uniform network approximation of the embedding itself.
For smooth embeddings of a ball this follows from `networkApproxOn_embedding`. -/
def ProjectedApproximation (d p q : ℕ) (hpq : p ≤ q) : Prop :=
  ∀ (K : Set (E d)), IsCompact K → ∀ (f : E d → E p), ContinuousOn f K →
    ∀ ε > 0, ∃ S : Set (E q), IsCompact S ∧ ∃ e : K ≃ₜ S,
      (∀ x : K, ‖proj hpq (e x) - f x‖ < ε) ∧
      ∀ η > 0, ∃ F : E d → E q, IsNetwork relu (q+1) F ∧ ∀ x : K, ‖F x - e x‖ < η

/-- Recover one additional scalar output on a fixed compact set. The first
coordinates of an approximable embedding supply the other outputs. -/
theorem approximate_extra_output {d p q : ℕ} {hpq : p ≤ q} (hq : 1 ≤ q)
    {K : Set (E d)} {f : E d → E (p+1)} (hf : ContinuousOn f K)
    (h : ∀ δ > 0, ∃ S : Set (E q), IsCompact S ∧ ∃ e : K ≃ₜ S,
      (∀ x : K, ‖proj hpq (e x) - proj (Nat.le_succ p) (f x)‖ < δ) ∧
      ∀ η > 0, ∃ F : E d → E q, IsNetwork relu (q+1) F ∧ ∀ x : K, ‖F x - e x‖ < η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : E d → E (p+1), IsNetwork relu (q+1) F ∧ ∀ x ∈ K, ‖F x - f x‖ < ε := by
  classical
  let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let δ : ℝ := ε / (16 * ((p : ℝ)+2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let P := proj (Nat.le_succ p)
  obtain ⟨S,hS,e,he,hnet⟩ := h δ hδ
  let scalar : C(K, ℝ) := ⟨fun x => f x (Fin.natAdd p 0),
    ((EuclideanSpace.proj (Fin.natAdd p 0)).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp hf))⟩
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq hS.isClosed (scalar.comp ⟨e.symm, e.symm.continuous⟩)
  let V : E q → E 1 := fun z => WithLp.toLp 2 (fun _ => v z)
  have hV : Continuous V := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => v.continuous)
  have hvx (x : K) : V (e x) 0 = f x (Fin.natAdd p 0) := by
    have h' := congrArg (fun a : C(S, ℝ) => a (e x)) hv
    change v (e x) = scalar (e.symm (e x)) at h'
    change v (e x) = scalar x
    simpa only [e.symm_apply_apply] using h'
  obtain ⟨b, hb, hSb⟩ := hS.isBounded.subset_closedBall_lt 0 0
  obtain ⟨Y, ⟨g, hg, D, T, hDT⟩, hY⟩ := exists_carries_near hV hb hδ
  let B : E (q+1) →ᵃ[ℝ] E (p+1) := affOf fun i => Fin.addCases
    (fun j => (coordA (Fin.castLE hpq j)).comp D) (fun _ => (coordA 0).comp T) i
  let J : E q → E (p+1) := fun z => B (g z)
  have hJ : IsNetwork relu (q+1) J := ⟨_, g, B, hg, rfl⟩
  have hJcont : Continuous J := (AffineMap.continuous_of_finiteDimensional B).comp
    (hg.continuous continuous_relu)
  have hJe (x : K) : ‖J (e x) - f x‖ < ε/2 := by
    have hb' := hSb (e x).property
    apply (norm_le_of_coord (a := 4*δ) (by positivity) ?_).trans_lt
    · dsimp [δ]
      push_cast
      field_simp
      linarith
    · intro i
      refine Fin.addCases (fun j => ?_) (fun _ => ?_) i
      · have hcoord := (abs_coord_le (proj hpq (e x) - P (f x)) j).trans_lt (he x)
        rw [PiLp.sub_apply] at hcoord ⊢
        have hj : Fin.castAdd 1 j = Fin.castLE (show p ≤ p+1 by omega) j := Fin.ext rfl
        simp only [J, B, affOf_apply, Fin.addCases_left, AffineMap.comp_apply, coordA_apply,
          (hDT _ hb').1]
        rw [hj]
        exact hcoord.le.trans (by linarith : δ ≤ 4*δ)
      · rename_i t
        have ht : t = 0 := Subsingleton.elim _ _
        subst t
        rw [PiLp.sub_apply]
        simpa [J, B, affOf_apply, coordA_apply, (hDT _ hb').2, hvx x] using hY _ hb' 0
  have hu := (isCompact_closedBall (0:E q) (b+1)).uniformContinuousOn_of_continuous hJcont.continuousOn
  obtain ⟨η, hη, hnear⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by positivity)
  obtain ⟨F,hF,hFe⟩ := hnet (min η 1) (lt_min hη zero_lt_one)
  refine ⟨J ∘ F, hJ.comp hF, fun x hx => ?_⟩
  let y : K := ⟨x,hx⟩
  have hdist : dist (F x) (e y : E q) < min η 1 := by simpa [dist_eq_norm, y] using hFe y
  have hy : dist (e y : E q) 0 ≤ b := hSb (e y).property
  have hFx : F x ∈ closedBall (0:E q) (b+1) := by
    apply (dist_triangle (F x) (e y) 0).trans
    linarith [hdist.trans_le (min_le_right _ _)]
  have hxy := hnear _ hFx _ (mem_closedBall.mpr (by linarith : dist (e y : E q) 0 ≤ b+1))
    (hdist.trans_le (min_le_left _ _))
  have herr := hJe y
  change dist (J (e y)) (f x) < ε/2 at herr
  change dist (J (F x)) (f x) < ε
  exact (dist_triangle _ (J (e y)) _).trans_lt (by linarith)

set_option maxHeartbeats 800000 in
/-- Projected embeddings which are approximable by networks of width q+1
give universal approximation at that width for one additional output. -/
theorem universal_of_projected {d p q : ℕ} {hpq : p ≤ q} (hq : 1 ≤ q)
    (h : ProjectedApproximation d p q hpq) : IsUniversalWidth relu d (p+1) (q+1) := by
  intro K hK f hf ε hε
  exact approximate_extra_output (hpq := hpq) hq hf
    (h K hK (fun x => proj (Nat.le_succ p) (f x))
      ((proj (Nat.le_succ p)).continuous_of_finiteDimensional.comp_continuousOn hf)) ε hε

end MinWidthReLU
