module

public import Mathlib
public import MinWidthReLU.Main

@[expose] public section

/-!
# Side proof: Theorem 1.1 with explicit pairs

A second proof of Theorem 1.1, written out in `PROOF.md`. The only topological
input is Borsuk-Ulam, as in the main proof. Here the pairs of points near
`(u,-u)` are given by an explicit formula in the Radon-Hurwitz frame. The
surjectivity of `Df_u + Df_(-u)` and the right inverse used in
`Obstruction.lean` are not needed. The Borsuk-Ulam step, the approximation by
injective maps and the upper bound are shared with the main proof. Nothing in the
main proof depends on this file.
-/

namespace MinWidthReLU.Direct

open Matrix

section

variable {n m : ℕ}

/-- A Radon-Hurwitz frame gives a function together with explicit pairs of points
`u + r q(u,t)`, `-u + r q(-u,-t)`, where `q(u,t) = V + s u` and
`q(-u,-t) = V - s u` in terms of the frame. -/
theorem exists_pairing_of_frame (h : HasFrame n m) :
    ∃ (f : (Fin n → ℝ) → Fin m → ℝ) (K : Set (Fin n → ℝ))
      (a : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ) (c : ℝ),
      Continuous f ∧ IsCompact K ∧ IsPairing f K a c := by
  classical
  obtain ⟨P, b, hPb⟩ := h
  set Q := params n m with hQ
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
  -- choose a small scale
  obtain ⟨L, hL⟩ := hQc.exists_bound_of_continuousOn hqc.continuousOn
  obtain ⟨L3, hL3⟩ := hQc.exists_bound_of_continuousOn hsc.continuousOn
  set Λ : ℝ := |L| + |L3| + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set η : ℝ := 1 / (4 * Λ) with hη
  have hη0 : 0 < η := by positivity
  have huc := (isCompact_closedBall (0 : Fin n → ℝ) 2).uniformContinuousOn_of_continuous
    (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη0
  set r : ℝ := min 1 (ρ / 2) / Λ with hr
  have hr0 : 0 < r := by positivity
  have hrΛ : r * Λ = min 1 (ρ / 2) := by rw [hr]; field_simp
  have hrem : ∀ p ∈ Q, ‖f (p.1 + r • q p) - f p.1 - fderiv ℝ f p.1 (r • q p)‖ ≤ r / 4 := by
    intro p hp
    have hu : p.1 ∈ unitSphere (Fin n) := hp.1
    have b1 : ‖r • q p‖ ≤ r * |L| := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left ((hL p hp).trans (le_abs_self _)) hr0.le
    have b2 : r * |L| ≤ min 1 (ρ / 2) := by
      rw [← hrΛ]; exact mul_le_mul_of_nonneg_left (by rw [hΛ]; linarith [abs_nonneg L3]) hr0.le
    have hsub : ∀ x ∈ Metric.closedBall p.1 ‖r • q p‖,
        ‖fderiv ℝ f x - fderiv ℝ f p.1‖ ≤ η := by
      intro x hx
      have hx1 : dist x p.1 ≤ min 1 (ρ / 2) := (Metric.mem_closedBall.mp hx).trans (b1.trans b2)
      have hx2 : x ∈ Metric.closedBall (0 : Fin n → ℝ) 2 := by
        rw [mem_closedBall_zero_iff]
        have : ‖x‖ ≤ ‖x - p.1‖ + ‖p.1‖ := by simpa using norm_add_le (x - p.1) p.1
        have h1 := norm_le_one_of_mem_unitSphere hu
        rw [dist_eq_norm] at hx1
        linarith [min_le_left 1 (ρ / 2)]
      have := hρ x hx2 p.1 (hball _ hu) (by linarith [min_le_right 1 (ρ / 2)])
      rw [dist_eq_norm] at this
      exact this.le
    have := (convex_closedBall p.1 ‖r • q p‖).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f p.1) (C := η)
      (fun x _ => hf.differentiable one_ne_zero x) hsub
      (x := p.1) (y := p.1 + r • q p) (by simp) (by simp)
    rw [add_sub_cancel_left] at this
    refine this.trans ((mul_le_mul_of_nonneg_left b1 hη0.le).trans ?_)
    have h1 : η * Λ = 1 / 4 := by rw [hη]; field_simp
    have h2 : |L| ≤ Λ := by rw [hΛ]; linarith [abs_nonneg L3]
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hη0.le hr0.le)]
  have hfe : ∀ u ∈ unitSphere (Fin n), f (-u) = f u := by
    intro u hu
    have hu' : u ⬝ᵥ u = 1 := by
      have : ∑ i, u i ^ 2 = 1 := hu
      simpa [dotProduct, sq] using this
    simp [f, hu', eG]
  have hac : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) => p.1 + r • q p :=
    continuous_fst.add (hqc.const_smul r)
  refine ⟨f, (fun p => p.1 + r • q p) '' Q, fun p => p.1 + r • q p, 2 * r, hf.continuous,
    hQc.image hac, hac.continuousOn, fun p hp => ⟨p, hp, rfl⟩, by positivity, ?_, ?_⟩
  · intro p hp he
    have hp1 : p.1 ∈ unitSphere (Fin n) := hp.1
    have h1 : (1 + r * s p) • p.1 = 0 := by
      have h2 : (2 : ℝ) • ((1 + r * s p) • p.1) = 0 := by
        have h3 := sub_eq_zero.mpr he
        rw [hqn, Prod.fst_neg] at h3
        rw [← h3]; simp only [q]; module
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h3 : p.1 ≠ 0 := by
      intro h0
      have : ∑ i, p.1 i ^ 2 = 1 := hp1
      simp [h0] at this
    have h4 := (smul_eq_zero.mp h1).resolve_right h3
    have h5 : |r * s p| < 1 := by
      rw [abs_mul, abs_of_pos hr0]
      have h6 : |s p| ≤ |L3| := (hL3 p hp).trans (le_abs_self _)
      have h7 : r * |L3| < r * Λ := mul_lt_mul_of_pos_left (by rw [hΛ]; linarith [abs_nonneg L]) hr0
      have := mul_le_mul_of_nonneg_left h6 hr0.le
      linarith [min_le_left 1 (ρ / 2)]
    linarith [(abs_lt.mp h5).1]
  · intro p hp
    have hp1 : p.1 ∈ unitSphere (Fin n) := hp.1
    have r1 := hrem p hp
    have r2 := hrem (-p) (neg_mem_params hp)
    have r3 := hmain p hp
    rw [Prod.fst_neg] at r2
    have e : f (p.1 + r • q p) - f ((-p).1 + r • q (-p)) - (2 * r) • p.2 =
        (f (p.1 + r • q p) - f p.1 - fderiv ℝ f p.1 (r • q p)) -
        (f (-p.1 + r • q (-p)) - f (-p.1) - fderiv ℝ f (-p.1) (r • q (-p))) +
        r • (fderiv ℝ f p.1 (q p) - fderiv ℝ f (-p.1) (q (-p)) - (2 : ℝ) • p.2) := by
      rw [Prod.fst_neg, hfe _ hp1, map_smul, map_smul]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have r4 := norm_sub_le (f (p.1 + r • q p) - f p.1 - fderiv ℝ f p.1 (r • q p))
      (f (-p.1 + r • q (-p)) - f (-p.1) - fderiv ℝ f (-p.1) (r • q (-p)))
    have r5 : ‖r • (fderiv ℝ f p.1 (q p) - fderiv ℝ f (-p.1) (q (-p)) - (2 : ℝ) • p.2)‖
        ≤ r * (1 / 2) := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_le_mul_of_nonneg_left r3 hr0.le
    linarith

end

theorem not_isUniversalWidth {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ)
    {k m m' : ℕ} (h1 : 1 ≤ m') (hmm : m' ≤ m) (hR : m' ≤ R (k + 1)) :
    ¬ IsUniversalWidth σ (k + 1) m (m' + k) := by
  obtain ⟨f, K, a, c, hf, hK, T⟩ := exists_pairing_of_frame ((hasFrame_R (k + 1)).mono hR)
  have hc := T.pos
  refine not_isUniversalWidth_of_obstruction hσ hm h1 hmm hf hK
    (show 0 < c / 8 by positivity) fun g h hg hh hclose hinj => ?_
  exact T.not_injective_lift rfl hg hh
    (fun x hx y hy e1 e2 => hinj hx hy (Prod.ext e1 e2)) fun x hx => (hclose x hx).le

/-- **Theorem 1.1, lower bound** (side proof). -/
theorem minWidth_lower_bound (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (σ : ℝ → ℝ) (hσ : Continuous σ) (hmono : Monotone σ ∨ Antitone σ) :
    ((n + min m (R n) : ℕ) : ℕ∞) ≤ minWidth σ n m := by
  refine le_iInf₂ fun w hw => ?_
  rw [Nat.cast_le]
  by_contra! hlt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ min m (R (k + 1)) :=
    le_min hm ((one_le_radonHurwitz _).trans (le_max_left _ _))
  exact not_isUniversalWidth hσ hmono h1 (min_le_left _ _) (min_le_right _ _)
    (hw.mono (by omega))

/-- **Theorem 1.1, equality for ReLU** (side proof). -/
theorem minWidth_relu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n) :
    minWidth relu n m = ((n + m : ℕ) : ℕ∞) := by
  refine le_antisymm (minWidth_le (isUniversalWidth_relu (by omega))) ?_
  have := minWidth_lower_bound n m hn hm relu continuous_relu (Or.inl monotone_relu)
  rwa [min_eq_left hR] at this

/-- **Theorem 1.1, equality for leaky ReLU** (side proof). -/
theorem minWidth_leakyRelu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    minWidth (leakyRelu a) n m = ((n + m : ℕ) : ℕ∞) := by
  refine le_antisymm (minWidth_le (isUniversalWidth_leakyRelu ha₀ ha₁ (by omega))) ?_
  have := minWidth_lower_bound n m hn hm (leakyRelu a) (continuous_leakyRelu a)
    (Or.inl (monotone_leakyRelu ha₀))
  rwa [min_eq_left hR] at this

end MinWidthReLU.Direct
