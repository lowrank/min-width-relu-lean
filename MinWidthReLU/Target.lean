module

public import Mathlib
public import MinWidthReLU.Corrugation
public import MinWidthReLU.BorsukUlam.Main

@[expose] public section

/-!
# The target function and its obstruction

`IsTarget f a c` says that `f(a(u,t)) - f(a(-u,-t))` is uniformly close to `c t`.
Radon-Hurwitz frames provide such targets (`exists_target`), and Borsuk-Ulam
shows that no function near a target has an injective lift to `ℝ^(n+m-1)`
(`IsTarget.not_injective_lift`).
-/

namespace MinWidthReLU

open Matrix

variable {n m : ℕ}

/-- Coincidence data for `f`, parametrized by `(u,t)` in `S^(n-1) × [-1,1]^m`. -/
structure IsTarget (f : (Fin n → ℝ) → Fin m → ℝ)
    (a : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ) (c : ℝ) : Prop where
  cont : Continuous f
  cont_pair : Continuous a
  pos : 0 < c
  ne : ∀ p, p.1 ∈ unitSphere (Fin n) → ‖p.2‖ ≤ 1 → a p ≠ a (-p)
  close : ∀ p, p.1 ∈ unitSphere (Fin n) → ‖p.2‖ ≤ 1 → ‖f (a p) - f (a (-p)) - c • p.2‖ ≤ c / 2

theorem neg_mem_unitSphere {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ∈ unitSphere ι) :
    -x ∈ unitSphere ι := by
  have : ∑ i, x i ^ 2 = 1 := hx
  change ∑ i, (-x) i ^ 2 = 1
  simpa using this

theorem norm_le_one_of_mem_unitSphere {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ unitSphere ι) : ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : x i ^ 2 ≤ 1 := by
    rw [← show ∑ i, x i ^ 2 = 1 from hx]
    exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

theorem isCompact_params (n m : ℕ) :
    IsCompact (unitSphere (Fin n) ×ˢ Metric.closedBall (0 : Fin m → ℝ) 1) :=
  (isCompact_unitSphere _).prod (isCompact_closedBall _ _)

/-- A Radon-Hurwitz frame gives a target. -/
theorem exists_target (h : HasFrame n m) : ∃ f a c, IsTarget (n := n) (m := m) f a c := by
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
  have hnegQ : ∀ p ∈ Q, -p ∈ Q := fun p hp =>
    ⟨neg_mem_unitSphere hp.1, by
      have := hp.2
      rw [mem_closedBall_zero_iff] at this ⊢
      simpa using this⟩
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
  refine ⟨f, fun p => p.1 + r • q p, 2 * r, hf.continuous, by fun_prop, by positivity, ?_, ?_⟩
  · intro p hp1 hp2 he
    have hp : p ∈ Q := ⟨hp1, by rwa [mem_closedBall_zero_iff]⟩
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
  · intro p hp1 hp2
    have hp : p ∈ Q := ⟨hp1, by rwa [mem_closedBall_zero_iff]⟩
    have r1 := hrem p hp
    have r2 := hrem (-p) (hnegQ p hp)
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

/-- Near a target there is no function with an injective lift to `ℝ^(n+m-1)`. -/
theorem IsTarget.not_injective_lift {k : ℕ} (hk : n = k + 1) {f : (Fin n → ℝ) → Fin m → ℝ}
    {a : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ} {c : ℝ} (T : IsTarget f a c)
    {g : (Fin n → ℝ) → Fin m → ℝ} {h : (Fin n → ℝ) → Fin k → ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (hinj : ∀ x y, g x = g y → h x = h y → x = y)
    (hclose : ∀ p, p.1 ∈ unitSphere (Fin n) → ‖p.2‖ ≤ 1 → ‖g (a p) - f (a p)‖ ≤ c / 8) :
    False := by
  classical
  set Q := unitSphere (Fin n) ×ˢ Metric.closedBall (0 : Fin m → ℝ) 1 with hQ
  have hQc : IsCompact Q := isCompact_params n m
  let A : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ := fun p => g (a p) - g (a (-p))
  let D : (Fin n → ℝ) × (Fin m → ℝ) → Fin k → ℝ := fun p => h (a p) - h (a (-p))
  have hac := T.cont_pair
  have hA : Continuous A := by
    exact (hg.comp hac).sub (hg.comp (hac.comp continuous_neg))
  have hD : Continuous D := by
    exact (hh.comp hac).sub (hh.comp (hac.comp continuous_neg))
  have hAodd : ∀ p, A (-p) = -A p := fun p => by simp [A]
  have hDodd : ∀ p, D (-p) = -D p := fun p => by simp [D]
  have hc := T.pos
  have hAt : ∀ p ∈ Q, ‖A p - c • p.2‖ ≤ 3 / 4 * c := by
    intro p hp
    have hp2 : ‖p.2‖ ≤ 1 := by simpa using hp.2
    have h1 := T.close p hp.1 hp2
    have h2 := hclose p hp.1 hp2
    have h3 := hclose (-p) (neg_mem_unitSphere hp.1) (by simpa using hp2)
    have e : A p - c • p.2 = (f (a p) - f (a (-p)) - c • p.2) +
        ((g (a p) - f (a p)) - (g (a (-p)) - f (a (-p)))) := by simp only [A]; abel
    rw [e]
    have h4 := norm_add_le (f (a p) - f (a (-p)) - c • p.2)
      ((g (a p) - f (a p)) - (g (a (-p)) - f (a (-p))))
    have h5 := norm_sub_le (g (a p) - f (a p)) (g (a (-p)) - f (a (-p)))
    linarith
  -- coordinates on the sphere of `ℝ^n × ℝ^m`
  let ι := Fin n ⊕ Fin m
  let y : (ι → ℝ) → Fin n → ℝ := fun x i => x (Sum.inl i)
  let z : (ι → ℝ) → Fin m → ℝ := fun x i => x (Sum.inr i)
  let θ : (ι → ℝ) → ℝ := fun x => √(∑ i, y x i ^ 2)
  let μ : (ι → ℝ) → ℝ := fun x => max (θ x) ‖z x‖
  let P : (ι → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) := fun x => ((θ x)⁻¹ • y x, (μ x)⁻¹ • z x)
  have hy : Continuous y := by fun_prop
  have hz : Continuous z := by fun_prop
  have hθ : Continuous θ := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    exact ((continuous_apply i).comp hy).pow 2
  have hμ : Continuous μ := hθ.max hz.norm
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => Real.sqrt_nonneg _
  have hθsq : ∀ x, θ x ^ 2 = ∑ i, y x i ^ 2 := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy0 : ∀ x, θ x = 0 → y x = 0 := by
    intro x hx
    have h1 := hθsq x
    rw [hx, zero_pow two_ne_zero, eq_comm,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h1
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp (h1 i (Finset.mem_univ i))
  have hPQ : ∀ x, θ x ≠ 0 → P x ∈ Q := by
    intro x hx
    have hx0 : 0 < θ x := lt_of_le_of_ne (hθ0 x) hx.symm
    have hμ0 : 0 < μ x := lt_of_lt_of_le hx0 (le_max_left _ _)
    constructor
    · change ∑ i, ((θ x)⁻¹ • y x) i ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hθsq]
      field_simp
    · rw [mem_closedBall_zero_iff]
      change ‖(μ x)⁻¹ • z x‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hμ0.le, inv_mul_le_iff₀ hμ0, mul_one]
      exact le_max_right _ _
  have hyodd : ∀ x, y (-x) = -y x := fun x => rfl
  have hzodd : ∀ x, z (-x) = -z x := fun x => rfl
  have hθeven : ∀ x, θ (-x) = θ x := fun x => by simp [θ, hyodd]
  have hμeven : ∀ x, μ (-x) = μ x := fun x => by simp only [μ, hθeven, hzodd, norm_neg]
  have hPodd : ∀ x, P (-x) = -P x := fun x => by
    simp only [P, hθeven, hμeven, hyodd, hzodd, smul_neg, Prod.neg_mk]
  -- multiplying by `θ` removes the singularity
  have hscale : ∀ {κ : Type} [Fintype κ] (F : (Fin n → ℝ) × (Fin m → ℝ) → κ → ℝ),
      Continuous F → Continuous fun x => θ x • F (P x) := by
    intro κ _ F hF
    obtain ⟨M, hM⟩ := hQc.exists_bound_of_continuousOn hF.continuousOn
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : θ x = 0
    · have hb : ∀ x', ‖θ x' • F (P x')‖ ≤ θ x' * |M| := by
        intro x'
        rw [norm_smul, Real.norm_of_nonneg (hθ0 x')]
        by_cases hx' : θ x' = 0
        · simp [hx']
        · exact mul_le_mul_of_nonneg_left ((hM _ (hPQ x' hx')).trans (le_abs_self _)) (hθ0 x')
      unfold ContinuousAt
      have e0 : θ x • F (P x) = 0 := by rw [hx, zero_smul]
      change Filter.Tendsto _ _ (nhds (θ x • F (P x)))
      rw [e0]
      refine squeeze_zero_norm hb ?_
      have : Filter.Tendsto (fun x' => θ x' * |M|) (nhds x) (nhds (θ x * |M|)) :=
        (hθ.mul (continuous_const (y := |M|))).tendsto x
      rwa [hx, zero_mul] at this
    · have hx0 : 0 < θ x := lt_of_le_of_ne (hθ0 x) (Ne.symm hx)
      have hμ0 : μ x ≠ 0 := (lt_of_lt_of_le hx0 (le_max_left _ _)).ne'
      refine hθ.continuousAt.smul (hF.continuousAt.comp ?_)
      exact ((hθ.continuousAt.inv₀ hx).smul hy.continuousAt).prodMk
        ((hμ.continuousAt.inv₀ hμ0).smul hz.continuousAt)
  let Φ : (ι → ℝ) → (Fin m ⊕ Fin k) → ℝ := fun x => Sum.elim
    (θ x • A (P x) + (c * max (‖z x‖ - θ x) 0) • z x) (θ x • D (P x))
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp ((hscale A hA).add
        ((continuous_const.mul ((hz.norm.sub hθ).max continuous_const)).smul hz))
    · exact (continuous_apply i).comp (hscale D hD)
  obtain ⟨x, hx, h0⟩ := borsuk_ulam (ι := ι) (κ := Fin m ⊕ Fin k)
    (by simp only [ι, Fintype.card_sum, Fintype.card_fin]; omega) Φ hΦ.continuousOn (by
      intro x _
      funext i
      rcases i with i | i
      · simp only [Φ, Sum.elim_inl, hθeven, hPodd, hAodd, hzodd, norm_neg, Pi.neg_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Φ, Sum.elim_inr, hθeven, hPodd, hDodd, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul]
        ring)
  have h1 : θ x • A (P x) + (c * max (‖z x‖ - θ x) 0) • z x = 0 := by
    funext i; exact congrFun h0 (Sum.inl i)
  have h2 : θ x • D (P x) = 0 := by
    funext i; exact congrFun h0 (Sum.inr i)
  by_cases hθx : θ x = 0
  · have hz0 : z x ≠ 0 := by
      intro hz0
      have h3 : ∑ i, x i ^ 2 = 1 := hx
      rw [Fintype.sum_sum_type] at h3
      have h4 : ∀ i, x (Sum.inl i) = 0 := fun i => congrFun (hy0 x hθx) i
      have h5 : ∀ i, x (Sum.inr i) = 0 := fun i => congrFun hz0 i
      simp [h4, h5] at h3
    rw [hθx, zero_smul, zero_add, sub_zero, max_eq_left (norm_nonneg _)] at h1
    have := (smul_eq_zero.mp h1).resolve_right hz0
    exact (mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr hz0)) this
  · have hx0 : 0 < θ x := lt_of_le_of_ne (hθ0 x) (Ne.symm hθx)
    have hp := hPQ x hθx
    have hD0 : D (P x) = 0 := (smul_eq_zero.mp h2).resolve_left hθx
    have hp2 : ‖(P x).2‖ ≤ 1 := by simpa using hp.2
    by_cases hle : ‖z x‖ ≤ θ x
    · rw [max_eq_right (by linarith), mul_zero, zero_smul, add_zero] at h1
      have hA0 : A (P x) = 0 := (smul_eq_zero.mp h1).resolve_left hθx
      exact T.ne _ hp.1 hp2 (hinj _ _ (sub_eq_zero.mp hA0) (sub_eq_zero.mp hD0))
    · push Not at hle
      have hμx : μ x = ‖z x‖ := max_eq_right hle.le
      have hzpos : 0 < ‖z x‖ := hx0.trans hle
      have hm : Nonempty (Fin m) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have : z x = 0 := Subsingleton.elim _ _
        simp [this] at hzpos
      obtain ⟨j, hj⟩ : ∃ j, |z x j| = ‖z x‖ := by
        obtain ⟨j, hj⟩ := (Finite.exists_max fun j => ‖z x j‖)
        refine ⟨j, le_antisymm (norm_le_pi_norm (z x) j) ?_⟩
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj
      have h3 := (norm_le_pi_norm _ j).trans (hAt (P x) hp)
      have h4 : (P x).2 j = z x j / ‖z x‖ := by
        change ((μ x)⁻¹ • z x) j = _
        rw [hμx, Pi.smul_apply, smul_eq_mul]; ring
      have h5 := congrFun h1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h5
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4, Real.norm_eq_abs, abs_le] at h3
      have h6 : 0 < c * max (‖z x‖ - θ x) 0 := mul_pos hc (lt_max_of_lt_left (by linarith))
      rcases abs_cases (z x j) with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · have h9 : z x j = ‖z x‖ := by rw [← hj, h7]
        rw [h9, div_self hzpos.ne'] at h3
        have h10 : 0 < A (P x) j := by linarith [h3.1]
        have := mul_pos hx0 h10
        have := mul_pos h6 (h9 ▸ hzpos)
        linarith
      · have h9 : z x j = -‖z x‖ := by rw [← hj, h7, neg_neg]
        rw [h9, neg_div, div_self hzpos.ne'] at h3
        have h10 : 0 < -A (P x) j := by linarith [h3.2]
        have h11 := mul_pos hx0 h10
        have h12 := mul_pos h6 hzpos
        rw [h9] at h5
        nlinarith

end MinWidthReLU
