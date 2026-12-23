module

public import Mathlib
public import MinWidthReLU.Phillips
public import MinWidthReLU.Main

@[expose] public section

/-!
# Theorem 1.1 through Phillips' submersion theorem

This follows the proof in the paper. The Radon-Hurwitz matrices give `R(n)`
independent sections of `(n+1)γ ≅ TℝP^(n-1) ⊕ 1 ⊕ γ`. Their adjoint is a bundle
epimorphism `TE → ℝ^m`, where `E` is the total space of `1 ⊕ γ`. Phillips'
theorem gives a submersion `P` near the zero section, and

  `f(u + s u) = P([u], s, s ℓ_u)`

satisfies `f(u) = f(-u)` and `im Df_u + im Df_(-u) = ℝ^m` on the sphere. The
obstruction in `Obstruction.lean` then applies. There the common zero comes from
the Borsuk-Ulam theorem instead of Thom classes.
-/

namespace MinWidthReLU.PhillipsRoute

open Matrix
open scoped ContDiff

variable {n m : ℕ}

theorem dotProduct_self_of_mem {u : Fin n → ℝ} (hu : u ∈ unitSphere (Fin n)) : u ⬝ᵥ u = 1 := by
  have : ∑ i, u i ^ 2 = 1 := hu
  simpa [dotProduct, sq] using this

/-- The adjoint of `m` independent sections of `(n+1)γ` is a bundle epimorphism
`TE → ℝ^m`. -/
theorem exists_formalSubmersion (h : HasFrame n m) :
    ∃ L : (Fin n → ℝ) × ℝ → ((Fin n → ℝ) × ℝ →L[ℝ] (Fin m → ℝ)), IsFormalSubmersion L := by
  obtain ⟨P, b, hPb⟩ := h
  let L : (Fin n → ℝ) × ℝ → ((Fin n → ℝ) × ℝ →L[ℝ] (Fin m → ℝ)) := fun p =>
    ContinuousLinearMap.pi fun α =>
      ∑ i, (P α *ᵥ p.1) i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) +
      (b α ⬝ᵥ p.1) • ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ
  have hLa : ∀ p w α, L p w α = (P α *ᵥ p.1) ⬝ᵥ w.1 + (b α ⬝ᵥ p.1) * w.2 := by
    intro p w α
    simp [L, dotProduct]
  refine ⟨L, ?_, ?_, ?_⟩
  · refine Continuous.continuousOn (continuous_clm_apply.mpr fun w => continuous_pi fun α => ?_)
    simp only [hLa]
    exact ((continuous_const.matrix_mulVec continuous_fst).dotProduct continuous_const).add
      ((continuous_const.dotProduct continuous_fst).mul continuous_const)
  · intro p _
    refine ContinuousLinearMap.ext fun w => funext fun α => ?_
    change L (-p) w α = -(L p w α)
    rw [hLa, hLa, Prod.fst_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
    ring
  · intro p hp y
    have hp0 : p.1 ⬝ᵥ p.1 ≠ 0 := fun h0 => hp (dotProduct_self_eq_zero.mp h0)
    refine ⟨(∑ β, ((p.1 ⬝ᵥ p.1)⁻¹ * y β) • (P β *ᵥ p.1),
      ∑ β, ((p.1 ⬝ᵥ p.1)⁻¹ * y β) * (b β ⬝ᵥ p.1)), ?_⟩
    funext α
    rw [hLa]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    calc ∑ β, ((p.1 ⬝ᵥ p.1)⁻¹ * y β * ((P α *ᵥ p.1) ⬝ᵥ (P β *ᵥ p.1)) +
          (b α ⬝ᵥ p.1) * ((p.1 ⬝ᵥ p.1)⁻¹ * y β * (b β ⬝ᵥ p.1)))
        = ∑ β, (p.1 ⬝ᵥ p.1)⁻¹ * y β * (if α = β then p.1 ⬝ᵥ p.1 else 0) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← hPb]; ring
      _ = y α := by simp; field_simp

/-- The Euclidean norm on `ℝ^n`. -/
noncomputable def enorm (x : Fin n → ℝ) : ℝ := √(x ⬝ᵥ x)

theorem continuous_enorm : Continuous (enorm : (Fin n → ℝ) → ℝ) :=
  Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)

/-- The function `f(u + s u) = P([u], s, s ℓ_u)` satisfies the antipodal condition. -/
theorem exists_isAntipodal_of_phillips (h : HasFrame n m) :
    ∃ f : (Fin n → ℝ) → Fin m → ℝ, Continuous f ∧ IsAntipodal {x | x ≠ 0} f := by
  obtain ⟨L, hL⟩ := exists_formalSubmersion h
  obtain ⟨P, hP, eP, U, _, hU, _, hsurj⟩ := phillips hL
  have hν : ∀ u ∈ unitSphere (Fin n), enorm u = 1 := fun u hu => by
    rw [enorm, dotProduct_self_of_mem hu, Real.sqrt_one]
  have hdot : ContDiff ℝ 1 fun x : Fin n → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
  -- in the coordinates `(x,τ)`, the point `([u], s, s ℓ_u)` is `((1+s)u, s)`
  let f : (Fin n → ℝ) → Fin m → ℝ := fun x => P (x, enorm x - 1)
  have hfc : Continuous f :=
    hP.continuous.comp (continuous_id.prodMk (continuous_enorm.sub continuous_const))
  have hne : ∀ u ∈ unitSphere (Fin n), u ≠ 0 := by
    rintro u hu rfl
    have := dotProduct_self_of_mem hu
    simp at this
  have hdf : ∀ u ∈ unitSphere (Fin n), ∀ v, fderiv ℝ f u v = fderiv ℝ P (u, 0) (v, u ⬝ᵥ v) := by
    intro u hu v
    have d1 : HasFDerivAt (fun x : Fin n → ℝ => x ⬝ᵥ x)
        (∑ i, (u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) u := by
      unfold dotProduct
      exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i u).mul (hasFDerivAt_apply i u)
    have d2 := (d1.sqrt (by rw [dotProduct_self_of_mem hu]; exact one_ne_zero)).sub_const 1
    have d3 := (hasFDerivAt_id u).prodMk d2
    have e0 : (u, enorm u - 1) = (u, (0 : ℝ)) := by rw [hν u hu, sub_self]
    have d4 : HasFDerivAt P (fderiv ℝ P (u, 0)) (u, enorm u - 1) := by
      rw [e0]; exact (hP.differentiable (by simp) _).hasFDerivAt
    have d5 := HasFDerivAt.comp u d4 d3
    refine (congrArg (fun L => L v) d5.fderiv).trans ?_
    have e : ((1 / (2 * √(u ⬝ᵥ u))) •
        ∑ i, (u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) v = u ⬝ᵥ v := by
      rw [dotProduct_self_of_mem hu, Real.sqrt_one]
      simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, ← two_mul, ← Finset.mul_sum, dotProduct]
      ring
    exact congrArg (fun r => fderiv ℝ P (u, 0) (v, r)) e
  have fP : ∀ p w, fderiv ℝ P (-p) w = -fderiv ℝ P p w := by
    intro p w
    have h1 : HasFDerivAt (fun x => P (-x))
        ((fderiv ℝ P (-p)).comp (-ContinuousLinearMap.id ℝ _)) p :=
      HasFDerivAt.comp p (hP.differentiable (by simp) (-p)).hasFDerivAt (hasFDerivAt_id p).neg
    rw [show (fun x => P (-x)) = P from funext eP] at h1
    rw [h1.fderiv]; simp
  refine ⟨f, hfc, isOpen_ne, hne, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ⬝ᵥ x ≠ 0 := fun h0 => hx (dotProduct_self_eq_zero.mp h0)
    have h1 : ContDiffAt ℝ 1 (fun x : Fin n → ℝ => (x, enorm x - 1)) x :=
      contDiffAt_id.prodMk ((hdot.contDiffAt.sqrt hx0).sub contDiffAt_const)
    exact ((hP.of_le (by simp)).contDiffAt.comp x h1).contDiffWithinAt
  · intro u hu
    simp only [f]
    rw [hν _ (neg_mem_unitSphere hu), hν u hu, sub_self, ← eP (u, 0)]
    simp
  · intro u hu t
    have hu' := dotProduct_self_of_mem hu
    obtain ⟨⟨a, b⟩, hab⟩ := hsurj (u, 0) (hU ⟨hu, rfl⟩) t
    -- `(0,1,ℓ_u)` and `(0,1,-ℓ_u)` span the vertical plane
    refine ⟨(1 / 2 : ℝ) • a + (b / 2) • u, -((1 / 2 : ℝ) • a) + (b / 2) • u, ?_⟩
    have e0 : ((-u, 0) : (Fin n → ℝ) × ℝ) = -(u, 0) := by simp
    rw [hdf u hu, hdf _ (neg_mem_unitSphere hu), e0, fP, ← sub_eq_add_neg, ← map_sub, ← hab]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub]; module
    · simp only [Prod.snd_sub, dotProduct_add, dotProduct_neg, neg_dotProduct, dotProduct_smul,
        smul_eq_mul, hu']
      ring

theorem not_isUniversalWidth {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ)
    {k m m' : ℕ} (h1 : 1 ≤ m') (hmm : m' ≤ m) (hR : m' ≤ R (k + 1)) :
    ¬ IsUniversalWidth σ (k + 1) m (m' + k) := by
  obtain ⟨f, hfc, hf⟩ := exists_isAntipodal_of_phillips ((hasFrame_R (k + 1)).mono hR)
  -- the closed annulus `1/2 ≤ |x| ≤ 2`
  set K : Set (Fin (k + 1) → ℝ) := {x | 1 / 2 ≤ enorm x ∧ enorm x ≤ 2} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_enorm).inter
        (isClosed_le continuous_enorm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : Fin (k + 1) → ℝ)) (r := 2)).subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    refine (Real.abs_le_sqrt ?_).trans hx.2
    rw [sq]
    exact Finset.single_le_sum (f := fun i => x i * x i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hKU : K ⊆ {x | x ≠ 0} := by
    rintro x hx rfl
    have := hx.1
    simp [enorm] at this
    linarith
  have hSK : unitSphere (Fin (k + 1)) ⊆ interior K := by
    have ho : IsOpen {x : Fin (k + 1) → ℝ | 1 / 2 < enorm x ∧ enorm x < 2} :=
      (isOpen_lt continuous_const continuous_enorm).inter
        (isOpen_lt continuous_enorm continuous_const)
    have hs : {x : Fin (k + 1) → ℝ | 1 / 2 < enorm x ∧ enorm x < 2} ⊆ K :=
      fun x hx => ⟨hx.1.le, hx.2.le⟩
    refine fun u hu => interior_maximal hs ho ?_
    have : enorm u = 1 := by rw [enorm, dotProduct_self_of_mem hu, Real.sqrt_one]
    change 1 / 2 < enorm u ∧ enorm u < 2
    rw [this]; norm_num
  obtain ⟨ε, hε, hobs⟩ := hf.not_injective_lift rfl hKU hSK
  exact not_isUniversalWidth_of_obstruction hσ hm h1 hmm hfc hKc hε hobs

/-- **Theorem 1.1, lower bound** (via Phillips' theorem). -/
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

/-- **Theorem 1.1, equality for ReLU** (via Phillips' theorem). -/
theorem minWidth_relu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n) :
    minWidth relu n m = ((n + m : ℕ) : ℕ∞) := by
  refine le_antisymm (minWidth_le (isUniversalWidth_relu (by omega))) ?_
  have := minWidth_lower_bound n m hn hm relu continuous_relu (Or.inl monotone_relu)
  rwa [min_eq_left hR] at this

/-- **Theorem 1.1, equality for leaky ReLU** (via Phillips' theorem). -/
theorem minWidth_leakyRelu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    minWidth (leakyRelu a) n m = ((n + m : ℕ) : ℕ∞) := by
  refine le_antisymm (minWidth_le (isUniversalWidth_leakyRelu ha₀ ha₁ (by omega))) ?_
  have := minWidth_lower_bound n m hn hm (leakyRelu a) (continuous_leakyRelu a)
    (Or.inl (monotone_leakyRelu ha₀))
  rwa [min_eq_left hR] at this

end MinWidthReLU.PhillipsRoute
