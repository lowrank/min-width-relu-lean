module

public import Mathlib
public import MinWidthReLU.Corrugation
public import MinWidthReLU.Obstruction

@[expose] public section

/-!
# The target function (Proposition 3.3)

From a Radon-Hurwitz frame and the corrugation lemma we obtain
`f = G + ½(|x|² - 1) C` with `f(u) = f(-u)` and `im Df_u + im Df_(-u) = ℝ^m`
on the unit sphere.
-/

namespace MinWidthReLU

open Matrix

variable {n m : ℕ}

/-- **Proposition 3.3 of the paper.** A Radon-Hurwitz frame gives a function on
`ℝ^n` satisfying the antipodal condition. -/
theorem exists_isAntipodal (h : HasFrame n m) :
    ∃ f : (Fin n → ℝ) → Fin m → ℝ, IsAntipodal Set.univ f := by
  classical
  obtain ⟨P, b, hPb⟩ := h
  set Q := unitSphere (Fin n) ×ˢ Metric.closedBall (0 : Fin m → ℝ) 1 with hQ
  have hQc : IsCompact Q := isCompact_params n m
  -- the linear data of the frame
  let w : Fin n → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := fun i =>
    LinearMap.toContinuousLinearMap (LinearMap.pi fun α => (LinearMap.proj i) ∘ₗ (P α).vecMulLinear)
  have hw : ∀ i v α, w i v α = (v ᵥ* P α) i := fun i v α => rfl
  let B : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of b))
  have hB : ∀ u α, B u α = b α ⬝ᵥ u := fun u α => rfl
  let V : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ := fun p => ∑ α, p.2 α • (P α *ᵥ p.1)
  let S : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun p => ∑ α, p.2 α * (b α ⬝ᵥ p.1)
  have hVc : Continuous V := continuous_finsetSum _ fun α _ => by
    exact ((continuous_apply α).comp continuous_snd).smul
      (Continuous.matrix_mulVec continuous_const continuous_fst)
  have hSc : Continuous S := continuous_finsetSum _ fun α _ => by
    exact ((continuous_apply α).comp continuous_snd).mul
      (Continuous.dotProduct continuous_const continuous_fst)
  have hframe : ∀ p : (Fin n → ℝ) × (Fin m → ℝ), p.1 ∈ unitSphere (Fin n) →
      ∑ i, p.1 i • w i (V p) + S p • B p.1 = p.2 := by
    rintro ⟨u, t⟩ hu
    have hu' : u ⬝ᵥ u = 1 := by
      have : ∑ i, u i ^ 2 = 1 := hu
      simpa [dotProduct, sq] using this
    funext β
    have h1 : (∑ i, u i • w i (V (u, t))) β = ∑ α, t α * ((P α *ᵥ u) ⬝ᵥ (P β *ᵥ u)) := by
      have : (∑ i, u i • w i (V (u, t))) β = (V (u, t) ᵥ* P β) ⬝ᵥ u := by
        simp only [Finset.sum_apply, Pi.smul_apply, hw, smul_eq_mul, dotProduct]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, ← Matrix.dotProduct_mulVec]
      simp only [V, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [Pi.add_apply, h1, Pi.smul_apply, hB, smul_eq_mul]
    simp only [S, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    calc ∑ α, (t α * ((P α *ᵥ u) ⬝ᵥ (P β *ᵥ u)) + t α * (b α ⬝ᵥ u) * (b β ⬝ᵥ u))
        = ∑ α, t α * (if α = β then u ⬝ᵥ u else 0) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← hPb]; ring
      _ = t β := by simp [hu']
  obtain ⟨L1, hL1⟩ := hQc.exists_bound_of_continuousOn hVc.continuousOn
  obtain ⟨L2, hL2⟩ := hQc.exists_bound_of_continuousOn hSc.continuousOn
  set ε : ℝ := 1 / (4 * (|L1| + |L2| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨G, C, φ, hG, hC, hφ, eG, eC, eφ, hcor⟩ := exists_corrugated w B Finset.univ ε hε0
  -- the target
  let f : (Fin n → ℝ) → Fin m → ℝ := fun x => G x + ((x ⬝ᵥ x - 1) / 2) • C x
  have hdot : ContDiff ℝ 1 fun x : Fin n → ℝ => x ⬝ᵥ x := by
    unfold dotProduct; fun_prop
  have hf : ContDiff ℝ 1 f := hG.add (((hdot.sub contDiff_const).div_const 2).smul hC)
  have hdf : ∀ u ∈ unitSphere (Fin n), ∀ v,
      fderiv ℝ f u v = fderiv ℝ G u v + (u ⬝ᵥ v) • C u := by
    intro u hu v
    have hu' : u ⬝ᵥ u = 1 := by
      have : ∑ i, u i ^ 2 = 1 := hu
      simpa [dotProduct, sq] using this
    have d1 : HasFDerivAt (fun x : Fin n → ℝ => x ⬝ᵥ x)
        (∑ i, (u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) u := by
      unfold dotProduct
      exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i u).mul (hasFDerivAt_apply i u)
    have d2 : HasFDerivAt (fun x : Fin n → ℝ => (x ⬝ᵥ x - 1) / 2)
        ((2 : ℝ)⁻¹ • ∑ i, (u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) u := by
      have := (d1.sub_const 1).const_mul (2 : ℝ)⁻¹
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only; ring
    have d3 := ((hG.differentiable one_ne_zero u).hasFDerivAt).add
      (d2.smul (hC.differentiable one_ne_zero u).hasFDerivAt)
    refine (congrArg (fun L => L v) d3.fderiv).trans ?_
    have e : (2 : ℝ)⁻¹ * ∑ i, (u i * v i + u i * v i) = u ⬝ᵥ v := by
      simp only [← two_mul, ← Finset.mul_sum, dotProduct]
      ring
    simp only [_root_.add_apply, _root_.smul_apply,
      _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hu', e]
    simp
  have fG : ∀ u v, fderiv ℝ G (-u) v = -fderiv ℝ G u v := by
    intro u v
    have h1 : HasFDerivAt (fun x => G (-x)) ((fderiv ℝ G (-u)).comp (-ContinuousLinearMap.id ℝ _)) u :=
      HasFDerivAt.comp u (hG.differentiable one_ne_zero (-u)).hasFDerivAt (hasFDerivAt_id u).neg
    have h2 : (fun x => G (-x)) = G := funext eG
    rw [h2] at h1
    rw [h1.fderiv]; simp
  have fφ : ∀ u v, fderiv ℝ φ (-u) v = fderiv ℝ φ u v := by
    intro u v
    have h1 : HasFDerivAt (fun x => φ (-x)) ((fderiv ℝ φ (-u)).comp (-ContinuousLinearMap.id ℝ _)) u :=
      HasFDerivAt.comp u (hφ.differentiable one_ne_zero (-u)).hasFDerivAt (hasFDerivAt_id u).neg
    have h2 : (fun x => φ (-x)) = fun x => -φ x := funext eφ
    rw [h2] at h1
    have h3 := h1.unique (hφ.differentiable one_ne_zero u).hasFDerivAt.neg
    have h4 := congrArg (fun L => L v) h3
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.id_apply, map_neg, neg_inj] at h4
    exact h4
  -- the perturbation direction
  let s : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun p => S p - fderiv ℝ φ p.1 (V p)
  let q : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ := fun p => V p + s p • p.1
  have hsc : Continuous s := hSc.sub
    (((hφ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hVc)
  have hqc : Continuous q := hVc.add (hsc.smul continuous_fst)
  have hVn : ∀ p, V (-p) = V p := fun p => by simp [V, Matrix.mulVec_neg]
  have hSn : ∀ p, S (-p) = S p := fun p => by simp [S]
  have hsn : ∀ p, s (-p) = s p := fun p => by
    simp only [s, hVn, hSn, Prod.fst_neg, fφ]
  have hqn : ∀ p, q (-p) = V p - s p • p.1 := fun p => by
    simp only [q, hVn, hsn, Prod.fst_neg, smul_neg, sub_eq_add_neg]
  have hball : ∀ u ∈ unitSphere (Fin n), u ∈ Metric.closedBall (0 : Fin n → ℝ) 2 := fun u hu => by
    rw [mem_closedBall_zero_iff]; exact (norm_le_one_of_mem_unitSphere hu).trans one_le_two
  have hmain : ∀ p ∈ Q,
      ‖fderiv ℝ f p.1 (q p) - fderiv ℝ f (-p.1) (q (-p)) - (2 : ℝ) • p.2‖ ≤ 1 / 2 := by
    intro p hp
    have hu : p.1 ∈ unitSphere (Fin n) := hp.1
    have hu' : p.1 ⬝ᵥ p.1 = 1 := by
      have : ∑ i, p.1 i ^ 2 = 1 := hu
      simpa [dotProduct, sq] using this
    obtain ⟨c1, c2⟩ := hcor p.1 (hball _ hu)
    have e1 : fderiv ℝ f p.1 (q p) - fderiv ℝ f (-p.1) (q (-p)) - (2 : ℝ) • p.2 =
        (2 : ℝ) • ((fderiv ℝ G p.1 (V p) - ∑ i, p.1 i • w i (V p) -
          fderiv ℝ φ p.1 (V p) • C p.1) + S p • (C p.1 - B p.1)) := by
      rw [hdf _ hu, hdf _ (neg_mem_unitSphere hu), fG, eC, hqn]
      have h1 : p.1 ⬝ᵥ q p = p.1 ⬝ᵥ V p + s p := by simp [q, dotProduct_add, hu']
      have h2 : -p.1 ⬝ᵥ (V p - s p • p.1) = -(p.1 ⬝ᵥ V p) + s p := by
        simp [dotProduct_sub, hu']
      rw [h1, h2]
      simp only [q, map_add, map_sub, map_smul]
      conv_lhs => rw [← hframe p hu]
      have h3 : s p = S p - fderiv ℝ φ p.1 (V p) := rfl
      rw [h3]
      module
    have b1 : ‖V p‖ ≤ |L1| := (hL1 p hp).trans (le_abs_self _)
    have b2 : ‖S p‖ ≤ |L2| := (hL2 p hp).trans (le_abs_self _)
    rw [e1, norm_smul, Real.norm_two]
    have b3 := (c2 (V p)).trans (mul_le_mul_of_nonneg_left b1 hε0.le)
    have b4 : ‖S p • (C p.1 - B p.1)‖ ≤ |L2| * ε := by
      rw [norm_smul]; exact mul_le_mul b2 c1 (norm_nonneg _) (abs_nonneg _)
    have b5 := norm_add_le (fderiv ℝ G p.1 (V p) - ∑ i, p.1 i • w i (V p) -
          fderiv ℝ φ p.1 (V p) • C p.1) (S p • (C p.1 - B p.1))
    have b6 : ε * (|L1| + |L2| + 1) = 1 / 4 := by rw [hε]; field_simp
    nlinarith
  have hfe : ∀ u ∈ unitSphere (Fin n), f (-u) = f u := by
    intro u hu
    have hu' : u ⬝ᵥ u = 1 := by
      have : ∑ i, u i ^ 2 = 1 := hu
      simpa [dotProduct, sq] using this
    simp [f, hu', eG]
  refine ⟨f, isOpen_univ, Set.subset_univ _, hf.contDiffOn, hfe, fun u hu => ?_⟩
  -- the images span a subspace that is almost everything, hence everything
  set W : Submodule ℝ (Fin m → ℝ) :=
    LinearMap.range (fderiv ℝ f u : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ⊔
      LinearMap.range (fderiv ℝ f (-u) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) with hW
  have hWtop : ∀ t, t ∈ W := by
    by_contra! hne
    obtain ⟨x₀, hx₀, hr⟩ := riesz_lemma (Submodule.closed_of_finiteDimensional W) hne
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hx0 : x₀ ≠ 0 := fun h => hx₀ (h ▸ W.zero_mem)
    have hxn : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    set p : (Fin n → ℝ) × (Fin m → ℝ) := (u, ‖x₀‖⁻¹ • x₀) with hp
    have hpQ : p ∈ Q := ⟨hu, by
      rw [mem_closedBall_zero_iff]
      change ‖‖x₀‖⁻¹ • x₀‖ ≤ 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']⟩
    have h1 := hmain p hpQ
    set y := fderiv ℝ f p.1 (q p) - fderiv ℝ f (-p.1) (q (-p)) with hy
    have hyW : y ∈ W := W.sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
    have h2 := hr ((‖x₀‖ / 2) • y) (W.smul_mem _ hyW)
    have h3 : x₀ - (‖x₀‖ / 2) • y = -((‖x₀‖ / 2) • (y - (2 : ℝ) • p.2)) := by
      have : x₀ = ‖x₀‖ • p.2 := by
        change x₀ = ‖x₀‖ • ‖x₀‖⁻¹ • x₀
        rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      nth_rewrite 1 [this]; module
    rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    nlinarith
  intro t
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, h⟩ := Submodule.mem_sup.mp (hWtop t)
  exact ⟨v, w, h⟩

end MinWidthReLU
