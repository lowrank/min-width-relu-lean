module

public import MinWidthReLU.GeneralPosition
public import MinWidthReLU.ProjectedWidth

@[expose] public section

namespace MinWidthReLU

open Set Metric

/-- Uniform approximation of one prescribed state on one compact set. -/
def NetworkApproxOn {d q : ℕ} (w : ℕ) (K : Set (E d)) (f : E d → E q) : Prop :=
  ∀ ε > 0, ∃ F : E d → E q, IsNetwork relu w F ∧ ∀ x ∈ K, ‖F x - f x‖ < ε

private theorem approx_linear_comp {d q p w : ℕ} {K : Set (E d)} {f : E d → E q}
    (hf : NetworkApproxOn w K f) (T : E q →ₗ[ℝ] E p) : NetworkApproxOn w K (T ∘ f) := by
  intro ε hε
  let L := T.toContinuousLinearMap
  have hL : 0 < ‖L‖ + 1 := by positivity
  obtain ⟨F,hF,herr⟩ := hf (ε / (‖L‖+1)) (div_pos hε hL)
  refine ⟨T ∘ F, hF.affine_comp T.toAffineMap, fun x hx ↦ ?_⟩
  change ‖T (F x) - T (f x)‖ < ε
  rw [← map_sub]
  apply (L.le_opNorm _).trans_lt
  have h := (lt_div_iff₀ hL).mp (herr x hx)
  nlinarith [norm_nonneg (F x - f x)]

theorem networkApproxOn_linear {d q : ℕ} {K : Set (E d)} (hK : IsCompact K)
    (A : E d →L[ℝ] E q) : NetworkApproxOn (q+1) K A := by
  obtain ⟨c,hc⟩ := exists_coord_bound (hK.image A.continuous)
  let T : E d →ᵃ[ℝ] E q := affOf fun i =>
    (coordA i).comp A.toLinearMap.toAffineMap + AffineMap.const ℝ _ c
  let B : E q →ᵃ[ℝ] E q := affOf fun i => coordA i - AffineMap.const ℝ _ c
  intro ε hε
  refine ⟨_, ⟨q, _, B, .first (Nat.le_succ q) T, rfl⟩, fun x hx ↦ ?_⟩
  have he : B (coordwise relu (T x)) = A x := by
    ext i
    change relu (A x i + c) - c = A x i
    rw [relu_of_nonneg (hc (A x) ⟨x,hx,rfl⟩ i)]
    ring
  simpa [he] using hε

/-- Replace coordinate i by the appended scalar coordinate. -/
private def replaceCoord {q : ℕ} (i : Fin q) : E (q+1) →ₗ[ℝ] E q where
  toFun z := WithLp.toLp 2 fun j => z (if j = i then Fin.last q else j.castSucc)
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl

/-- One extra neuron changes a single coordinate of a state that embeds K. -/
theorem networkApproxOn_replace {d q : ℕ} {K : Set (E d)} (hK : IsCompact K)
    {f g : E d → E q} (hf : Continuous f) (hi : InjOn f K)
    (hg : Continuous g) (i : Fin q) (hfg : ∀ x j, j ≠ i → g x j = f x j)
    (hnet : NetworkApproxOn (q+1) K f) : NetworkApproxOn (q+1) K g := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e := ((hf.comp continuous_subtype_val).isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hi x.property y.property h))).toIsEmbedding.toHomeomorph
  let u (x : E d) : E (q+1) :=
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun j => f x j) (g x i))
  have hfirst (x : E d) (j : Fin q) : u x j.castSucc = f x j :=
    Fin.snoc_castSucc (α := fun _ => ℝ) (g x i) (fun j => f x j) j
  have hlast (x : E d) : u x (Fin.last q) = g x i :=
    Fin.snoc_last (α := fun _ => ℝ) (g x i) (fun j => f x j)
  have hu : Continuous u := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [Fin.snoc_last]
      exact (PiLp.continuous_apply 2 _ i).comp hg
    · simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 _ l).comp hf
  have happ : NetworkApproxOn (q+1) K u := by
    intro ε hε
    apply approximate_extra_output (hpq := le_rfl) (by have := i.isLt; omega : 1 ≤ q) hu.continuousOn _ ε hε
    intro δ hδ
    refine ⟨_, isCompact_range (hf.comp continuous_subtype_val), e, fun x ↦ ?_, ?_⟩
    · have he : proj (le_refl q) (e x) = proj (Nat.le_succ q) (u x) := by
        ext j
        exact (hfirst x j).symm
      simpa [he] using hδ
    · intro η hη
      obtain ⟨F,hF,hFe⟩ := hnet η hη
      exact ⟨F,hF,fun x ↦ hFe x x.property⟩
  have heq : replaceCoord i ∘ u = g := by
    funext x
    ext j
    change u x (if j = i then Fin.last q else j.castSucc) = g x j
    by_cases h : j = i
    · simpa [h] using hlast x
    · simpa [h, hfg x j h] using hfirst x j
  rw [← heq]
  exact approx_linear_comp happ _

/-- Keep the first j coordinates of a target and set the rest to zero. -/
private def prefixMap (q j : ℕ) : E q →ₗ[ℝ] E q where
  toFun z := WithLp.toLp 2 fun i => if i.val < j then z i else 0
  map_add' x y := by ext i; by_cases h : i.val < j <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i.val < j <;> simp [h]

/-- Above twice the input dimension, one extra neuron suffices to overwrite
the coordinates of an embedded state one at a time. -/
theorem universal_general_position {d q : ℕ} (hq : 2*d < q) :
    IsUniversalWidth relu d q (q+1) := by
  intro K hK f hf ε hε
  obtain ⟨f',hf',hff⟩ := exists_continuous_extension hK hf
  obtain ⟨g,hg,hgf,-⟩ := hf'.exists_contDiff_approx 1 (ε := fun _ => ε/4)
    continuous_const (fun _ => by positivity)
  obtain ⟨b,hb,hKb⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let v (j : ℕ) := (prefixMap q j) ∘ g
  have hv (j : ℕ) : Differentiable ℝ (v j) :=
    (prefixMap q j).toContinuousLinearMap.differentiable.comp (hg.differentiable (by norm_num))
  obtain ⟨A,hA,hinj⟩ := exists_injective_linear_perturbation hq v hv
    (show 0 < ε / (4*(b+1)) by positivity)
  let S (j : ℕ) (x : E d) := v j x + A x
  have hS (j : ℕ) : Continuous (S j) := (hv j).continuous.add A.continuous
  have approx (j : ℕ) (hj : j ≤ q) : NetworkApproxOn (q+1) K (S j) := by
    induction j with
    | zero =>
      have hz : S 0 = A := by
        funext x; ext i
        change (if i.val < 0 then g x i else 0) + A x i = _
        simp
      rw [hz]
      exact networkApproxOn_linear hK A
    | succ j ih =>
      let i : Fin q := ⟨j,by omega⟩
      apply networkApproxOn_replace hK (hS j) (hinj j).injOn (hS (j+1)) i _ (ih (by omega))
      intro x l h
      have hlj : l.val ≠ j := fun e => h (Fin.ext e)
      change (if l.val < j+1 then g x l else 0) + _ = (if l.val < j then g x l else 0) + _
      by_cases hl : l.val < j
      · simp [hl, show l.val < j+1 by omega]
      · simp [hl, show ¬ l.val < j+1 by omega]
  obtain ⟨F,hF,hFS⟩ := approx q le_rfl (ε/4) (by positivity)
  refine ⟨F,hF,fun x hx ↦ ?_⟩
  have hqS : S q x = g x + A x := by
    ext i
    change (if i.val < q then g x i else 0) + A x i = _
    simp [i.isLt]
  have hAx := hA x
  have hnorm : ‖x‖ ≤ b := by simpa [mem_closedBall,dist_eq_norm] using hKb hx
  have hsmall : ‖A x‖ ≤ ε/4 := by
    apply hAx.trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4*(b+1))]
    nlinarith [mul_le_mul_of_nonneg_left hnorm hε.le]
  have h₂ : ‖S q x - g x‖ ≤ ε/4 := by simpa [hqS] using hsmall
  have h₃ : ‖g x - f x‖ < ε/4 := by simpa [dist_eq_norm, hff x hx] using hgf x
  have h₁ := dist_triangle (F x) (S q x) (g x)
  have h₄ := dist_triangle (F x) (g x) (f x)
  simp only [dist_eq_norm] at h₁ h₄
  linarith [hFS x hx]

/-- Hwang's width bound on arbitrary compact sets. -/
theorem minWidth_general_position (d r : ℕ) :
    minWidth relu d r ≤ ((max (2*d+1) r + 1 : ℕ) : ℕ∞) := by
  let q := max (2*d+1) r
  have hr : r ≤ q := le_max_right _ _
  apply minWidth_le
  intro K hK f hf
  have hu : NetworkApproxOn (q+1) K ((pad r q) ∘ f) :=
    universal_general_position (show 2*d < q from (Nat.lt_succ_self _).trans_le (le_max_left _ _))
      K hK _ ((pad r q).continuous_of_finiteDimensional.comp_continuousOn hf)
  have he : (proj hr) ∘ ((pad r q) ∘ f) = f := funext fun x => proj_pad hr (f x)
  rw [← he]
  exact approx_linear_comp hu (proj hr)

/-- In every input dimension at least two the first saving is finite. -/
theorem firstSaving_le_add_three {d : ℕ} (hd : 2 ≤ d) :
    firstSaving d ≤ ((d+3 : ℕ) : ℕ∞) := by
  apply firstSaving_le_of_lt (by omega : 0 < d+3)
  exact (minWidth_general_position d (d+3)).trans_lt (ENat.natCast_lt_natCast.mpr (by omega))

end MinWidthReLU
