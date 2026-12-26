module

public import Mathlib
public import MinWidthReLU.BorsukUlam.Main

@[expose] public section

/-!
# The Borsuk-Ulam obstruction

`IsAntipodal U f` is the antipodal condition: on the unit sphere,
`f(u) = f(-u)` and `im Df_u + im Df_(-u) = ℝ^m`. A right inverse of
`(v,w) ↦ Df_u v - Df_(-u) w` gives pairs of points near `(u,-u)` along which the
difference of `f` is close to a prescribed small vector. By Borsuk-Ulam, no
function near `f` has an injective lift to `ℝ^(n+m-1)`.
-/

namespace MinWidthReLU

open Matrix

variable {n m : ℕ}

/-- The antipodal condition, for a `C^1` function on an open neighborhood `U`
of the unit sphere. -/
structure IsAntipodal (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin m → ℝ) : Prop where
  isOpen : IsOpen U
  subset : unitSphere (Fin n) ⊆ U
  contDiffOn : ContDiffOn ℝ 1 f U
  even : ∀ u ∈ unitSphere (Fin n), f (-u) = f u
  surj : ∀ u ∈ unitSphere (Fin n), ∀ t, ∃ v w, fderiv ℝ f u v + fderiv ℝ f (-u) w = t

/-- The parameters `(u,t)` with `u` in the unit sphere and `‖t‖ ≤ 1`. -/
def params (n m : ℕ) : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  unitSphere (Fin n) ×ˢ Metric.closedBall 0 1

/-- Pairs `(a(u,t), a(-u,-t))` of distinct points of `K` along which the
difference of `f` is close to `c t`. -/
structure IsPairing (f : (Fin n → ℝ) → Fin m → ℝ) (K : Set (Fin n → ℝ))
    (a : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ) (c : ℝ) : Prop where
  cont_pair : ContinuousOn a (params n m)
  mem : ∀ p ∈ params n m, a p ∈ K
  pos : 0 < c
  ne : ∀ p ∈ params n m, a p ≠ a (-p)
  close : ∀ p ∈ params n m, ‖f (a p) - f (a (-p)) - c • p.2‖ ≤ c / 2

/-- A family of coincident pairs parametrized by a sphere in arbitrary input
space. Its sphere dimension determines how many additional heights can be ruled out. -/
structure FiberPairing {X : Type*} [TopologicalSpace X] (f : X → Fin m → ℝ) (K : Set X)
    (a : (Fin n → ℝ) × (Fin m → ℝ) → X) (c : ℝ) : Prop where
  cont_pair : ContinuousOn a (params n m)
  mem : ∀ p ∈ params n m, a p ∈ K
  pos : 0 < c
  ne : ∀ p ∈ params n m, a p ≠ a (-p)
  close : ∀ p ∈ params n m, ‖f (a p) - f (a (-p)) - c • p.2‖ ≤ c / 2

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
    IsCompact (params n m) :=
  (isCompact_unitSphere _).prod (isCompact_closedBall _ _)

theorem neg_mem_params {p : (Fin n → ℝ) × (Fin m → ℝ)} (hp : p ∈ params n m) :
    -p ∈ params n m :=
  ⟨neg_mem_unitSphere hp.1, by
    have := hp.2
    rw [mem_closedBall_zero_iff] at this ⊢
    simpa using this⟩

/-- The Jacobian matrix. -/
noncomputable def jac (f : (Fin n → ℝ) → Fin m → ℝ) (u : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ f u (Pi.single j 1) i

theorem jac_mulVec (f : (Fin n → ℝ) → Fin m → ℝ) (u v : Fin n → ℝ) :
    jac f u *ᵥ v = fderiv ℝ f u v := by
  have h : jac f u = LinearMap.toMatrix' (fderiv ℝ f u : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    ext i j; simp [jac, LinearMap.toMatrix'_apply]
  rw [h, LinearMap.toMatrix'_mulVec]; rfl

/-- The matrix `L_u L_uᵀ`, where `L_u (v,w) = Df_u v - Df_(-u) w`. -/
noncomputable def gram (f : (Fin n → ℝ) → Fin m → ℝ) (u : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  jac f u * (jac f u)ᵀ + jac f (-u) * (jac f (-u))ᵀ

theorem gram_neg (f : (Fin n → ℝ) → Fin m → ℝ) (u : Fin n → ℝ) : gram f (-u) = gram f u := by
  rw [gram, gram, neg_neg, add_comm]

theorem IsAntipodal.det_gram_ne_zero {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : IsAntipodal U f) {u : Fin n → ℝ} (hu : u ∈ unitSphere (Fin n)) :
    (gram f u).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have key : ∀ J : Matrix (Fin m) (Fin n) ℝ, x ⬝ᵥ ((J * Jᵀ) *ᵥ x) = (x ᵥ* J) ⬝ᵥ (x ᵥ* J) := by
    intro J
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h1 : (x ᵥ* jac f u) ⬝ᵥ (x ᵥ* jac f u) + (x ᵥ* jac f (-u)) ⬝ᵥ (x ᵥ* jac f (-u)) = 0 := by
    rw [← key, ← key, ← dotProduct_add, ← Matrix.add_mulVec]
    change x ⬝ᵥ (gram f u *ᵥ x) = 0
    rw [h0, dotProduct_zero]
  have hnn : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ y := fun y =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have h2 := dotProduct_self_eq_zero.mp (by linarith [hnn (x ᵥ* jac f u), hnn (x ᵥ* jac f (-u))] :
    (x ᵥ* jac f u) ⬝ᵥ (x ᵥ* jac f u) = 0)
  have h3 := dotProduct_self_eq_zero.mp (by linarith [hnn (x ᵥ* jac f u), hnn (x ᵥ* jac f (-u))] :
    (x ᵥ* jac f (-u)) ⬝ᵥ (x ᵥ* jac f (-u)) = 0)
  obtain ⟨v, w, hvw⟩ := hf.surj u hu x
  apply hx
  apply dotProduct_self_eq_zero.mp
  nth_rewrite 2 [← hvw]
  rw [dotProduct_add, ← jac_mulVec, ← jac_mulVec, Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, h2, h3, zero_dotProduct, zero_dotProduct, add_zero]

/-- The first component `Df_uᵀ (L_u L_uᵀ)⁻¹ t` of the right inverse `Q_u t`. -/
noncomputable def rightInv (f : (Fin n → ℝ) → Fin m → ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    Fin n → ℝ :=
  (jac f p.1)ᵀ *ᵥ (((gram f p.1).det⁻¹ • (gram f p.1).adjugate) *ᵥ p.2)

theorem IsAntipodal.rightInv_spec {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : IsAntipodal U f) (p : (Fin n → ℝ) × (Fin m → ℝ)) (hp : p.1 ∈ unitSphere (Fin n)) :
    fderiv ℝ f p.1 (rightInv f p) - fderiv ℝ f (-p.1) (rightInv f (-p)) = p.2 := by
  have h1 : gram f p.1 * ((gram f p.1).det⁻¹ • (gram f p.1).adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hf.det_gram_ne_zero hp),
      one_smul]
  have h2 : ∀ (J : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ),
      J *ᵥ (Jᵀ *ᵥ y) = (J * Jᵀ) *ᵥ y := fun J y => Matrix.mulVec_mulVec y J Jᵀ
  rw [← jac_mulVec, ← jac_mulVec, rightInv, rightInv, Prod.fst_neg, Prod.snd_neg, gram_neg,
    Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_neg, sub_neg_eq_add, h2, h2, ← Matrix.add_mulVec]
  change gram f p.1 *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem IsAntipodal.continuousOn_rightInv {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : IsAntipodal U f) : ContinuousOn (rightInv f) (params n m) := by
  have hD : ContinuousOn (jac f) (unitSphere (Fin n)) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have h1 := (hf.contDiffOn.continuousOn_fderiv_of_isOpen hf.isOpen le_rfl).mono hf.subset
    exact (continuous_apply i).comp_continuousOn (h1.clm_apply continuousOn_const)
  have hDn : ContinuousOn (fun u => jac f (-u)) (unitSphere (Fin n)) :=
    hD.comp continuous_neg.continuousOn fun u hu => neg_mem_unitSphere hu
  have htr : Continuous fun J : Matrix (Fin m) (Fin n) ℝ => J * Jᵀ :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  have hG : ContinuousOn (gram f) (unitSphere (Fin n)) :=
    (htr.comp_continuousOn hD).add (htr.comp_continuousOn hDn)
  have hN : ContinuousOn (fun u => (gram f u).det⁻¹ • (gram f u).adjugate)
      (unitSphere (Fin n)) := by
    have h1 : ContinuousOn (fun u => (gram f u).det) (unitSphere (Fin n)) :=
      (Continuous.matrix_det continuous_id).comp_continuousOn hG
    have h2 : ContinuousOn (fun u => (gram f u).adjugate) (unitSphere (Fin n)) :=
      (Continuous.matrix_adjugate continuous_id).comp_continuousOn hG
    exact (h1.inv₀ fun u hu => hf.det_gram_ne_zero hu).smul h2
  have hfst : Set.MapsTo (Prod.fst : (Fin n → ℝ) × (Fin m → ℝ) → _) (params n m)
      (unitSphere (Fin n)) := fun p hp => hp.1
  have hmv : ∀ {k l : ℕ}, Continuous fun q : Matrix (Fin k) (Fin l) ℝ × (Fin l → ℝ) =>
      q.1 *ᵥ q.2 := continuous_fst.matrix_mulVec continuous_snd
  have h3 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ((gram f p.1).det⁻¹ • (gram f p.1).adjugate) *ᵥ p.2) (params n m) :=
    hmv.comp_continuousOn ((hN.comp continuousOn_fst hfst).prodMk continuousOn_snd)
  have h4 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) => (jac f p.1)ᵀ) (params n m) :=
    (Continuous.matrix_transpose continuous_id).comp_continuousOn (hD.comp continuousOn_fst hfst)
  exact hmv.comp_continuousOn (h4.prodMk h3)

/-- The perturbed antipodal pairs `(u,-u) + r Q_u t`. -/
theorem IsAntipodal.exists_pairing {U K : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : IsAntipodal U f) (hKU : K ⊆ U) (hK : unitSphere (Fin n) ⊆ interior K) :
    ∃ a c, IsPairing f K a c := by
  have hSc := isCompact_unitSphere (Fin n)
  have hq := hf.continuousOn_rightInv
  obtain ⟨L0, hL0⟩ := (isCompact_params n m).exists_bound_of_continuousOn hq
  set Λ : ℝ := |L0| + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hL : ∀ p ∈ params n m, ‖rightInv f p‖ ≤ Λ := fun p hp =>
    (hL0 p hp).trans (by rw [hΛ]; linarith [le_abs_self L0])
  -- a compact neighborhood on which `Df` is uniformly continuous
  obtain ⟨ρ₁, hρ₁, hsub⟩ := hSc.exists_cthickening_subset_open isOpen_interior hK
  have hsubK : Metric.cthickening ρ₁ (unitSphere (Fin n)) ⊆ K := hsub.trans interior_subset
  have huc := (hSc.cthickening (r := ρ₁)).uniformContinuousOn_of_continuous
    ((hf.contDiffOn.continuousOn_fderiv_of_isOpen hf.isOpen le_rfl).mono
      (hsubK.trans hKU))
  set η : ℝ := 1 / (4 * Λ) with hη
  have hη0 : 0 < η := by positivity
  have hηΛ : η * Λ = 1 / 4 := by rw [hη]; field_simp
  obtain ⟨ρ₂, hρ₂, hρ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη0
  -- the sphere stays away from the origin
  obtain ⟨ρ₃, hρ₃, hzero⟩ : ∃ ρ₃ > 0, ∀ u ∈ unitSphere (Fin n), ρ₃ ≤ ‖u‖ := by
    have h0 : (0 : Fin n → ℝ) ∈ (unitSphere (Fin n))ᶜ := by
      intro h
      have : ∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2 = 1 := h
      simp at this
    obtain ⟨ρ₃, h1, h2⟩ := Metric.isOpen_iff.mp hSc.isClosed.isOpen_compl 0 h0
    refine ⟨ρ₃, h1, fun u hu => ?_⟩
    by_contra! hlt
    exact h2 (mem_ball_zero_iff.mpr hlt) hu
  set μ : ℝ := min ρ₁ (min (ρ₂ / 2) (ρ₃ / 2)) with hμ
  have hμ0 : 0 < μ := by positivity
  have m1 : μ ≤ ρ₁ := min_le_left _ _
  have m2 : μ ≤ ρ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : μ ≤ ρ₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set r : ℝ := μ / Λ with hr
  have hr0 : 0 < r := by positivity
  have hrΛ : r * Λ = μ := by rw [hr]; field_simp
  have hsmall : ∀ p ∈ params n m, ‖r • rightInv f p‖ ≤ μ := by
    intro p hp
    rw [norm_smul, Real.norm_of_nonneg hr0.le, ← hrΛ]
    exact mul_le_mul_of_nonneg_left (hL p hp) hr0.le
  have hthick : ∀ u ∈ unitSphere (Fin n), ∀ x, dist x u ≤ μ →
      x ∈ Metric.cthickening ρ₁ (unitSphere (Fin n)) := fun u hu x hx =>
    Metric.mem_cthickening_of_dist_le x u _ _ hu (hx.trans m1)
  have hmem : ∀ p ∈ params n m, p.1 + r • rightInv f p ∈ K := fun p hp =>
    hsubK (hthick p.1 hp.1 _ (by rw [dist_eq_norm, add_sub_cancel_left]; exact hsmall p hp))
  -- Taylor's expansion
  have hrem : ∀ p ∈ params n m,
      ‖f (p.1 + r • rightInv f p) - f p.1 - fderiv ℝ f p.1 (r • rightInv f p)‖ ≤ r / 4 := by
    intro p hp
    have hd : ∀ x ∈ Metric.closedBall p.1 μ, DifferentiableAt ℝ f x := fun x hx =>
      (hf.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hf.isOpen.mem_nhds (hKU (hsubK (hthick p.1 hp.1 x hx))))
    have hb : ∀ x ∈ Metric.closedBall p.1 μ, ‖fderiv ℝ f x - fderiv ℝ f p.1‖ ≤ η := by
      intro x hx
      have hx' : dist x p.1 ≤ μ := hx
      have := hρ x (hthick p.1 hp.1 x hx) p.1 (hthick p.1 hp.1 _ (by simpa using hμ0.le))
        (by linarith)
      rw [dist_eq_norm] at this
      exact this.le
    have := (convex_closedBall p.1 μ).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f p.1) (C := η) hd hb
      (x := p.1) (y := p.1 + r • rightInv f p) (by simpa using hμ0.le)
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hsmall p hp)
    rw [add_sub_cancel_left] at this
    refine this.trans ((mul_le_mul_of_nonneg_left (hsmall p hp) hη0.le).trans ?_)
    rw [← hrΛ]
    have : η * (r * Λ) = r * (η * Λ) := by ring
    rw [this, hηΛ]; linarith
  refine ⟨fun p => p.1 + r • rightInv f p, r, continuousOn_fst.add (hq.const_smul r), hmem, hr0,
    ?_, ?_⟩
  · intro p hp he
    have h1 : (2 : ℝ) • p.1 = r • rightInv f (-p) - r • rightInv f p := by
      have h2 := sub_eq_zero.mpr he
      rw [Prod.fst_neg] at h2
      rw [← sub_eq_zero, ← h2]; module
    have h3 := congrArg norm h1
    rw [norm_smul, Real.norm_two] at h3
    have h4 := norm_sub_le (r • rightInv f (-p)) (r • rightInv f p)
    linarith [hsmall p hp, hsmall _ (neg_mem_params hp), hzero p.1 hp.1]
  · intro p hp
    have r1 := hrem p hp
    have r2 := hrem _ (neg_mem_params hp)
    rw [Prod.fst_neg] at r2
    have e : f (p.1 + r • rightInv f p) - f ((-p).1 + r • rightInv f (-p)) - r • p.2 =
        (f (p.1 + r • rightInv f p) - f p.1 - fderiv ℝ f p.1 (r • rightInv f p)) -
        (f (-p.1 + r • rightInv f (-p)) - f (-p.1) -
          fderiv ℝ f (-p.1) (r • rightInv f (-p))) := by
      have h1 := hf.rightInv_spec p hp.1
      have h2 : r • p.2 = r • fderiv ℝ f p.1 (rightInv f p) -
          r • fderiv ℝ f (-p.1) (rightInv f (-p)) := by rw [← smul_sub, h1]
      rw [h2, Prod.fst_neg, hf.even _ hp.1, map_smul, map_smul]
      module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- An antipodal family on a sphere of dimension k rules out k additional heights. -/
theorem FiberPairing.not_injective_lift {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : n = k + 1) {f : X → Fin m → ℝ}
    {a : (Fin n → ℝ) × (Fin m → ℝ) → X} {c : ℝ} {K : Set X}
    (T : FiberPairing f K a c)
    {g : X → Fin m → ℝ} {h : X → Fin k → ℝ}
    (hg : ContinuousOn g K) (hh : ContinuousOn h K)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, g x = g y → h x = h y → x = y)
    (hclose : ∀ x ∈ K, ‖g x - f x‖ ≤ c / 8) : False := by
  classical
  set Q := unitSphere (Fin n) ×ˢ Metric.closedBall (0 : Fin m → ℝ) 1 with hQ
  have hQc : IsCompact Q := isCompact_params n m
  let A : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ := fun p => g (a p) - g (a (-p))
  let D : (Fin n → ℝ) × (Fin m → ℝ) → Fin k → ℝ := fun p => h (a p) - h (a (-p))
  have hac : ContinuousOn a Q := T.cont_pair
  have haK : ∀ p ∈ Q, a p ∈ K := fun p hp => T.mem p hp
  have hneg : ∀ p ∈ Q, -p ∈ Q := fun p hp => neg_mem_params hp
  have hac' : ContinuousOn (fun p => a (-p)) Q := hac.comp continuous_neg.continuousOn hneg
  have hA : ContinuousOn A Q :=
    (hg.comp hac haK).sub (hg.comp hac' fun p hp => haK _ (hneg p hp))
  have hD : ContinuousOn D Q :=
    (hh.comp hac haK).sub (hh.comp hac' fun p hp => haK _ (hneg p hp))
  have hAodd : ∀ p, A (-p) = -A p := fun p => by simp [A]
  have hDodd : ∀ p, D (-p) = -D p := fun p => by simp [D]
  have hc := T.pos
  have hAt : ∀ p ∈ Q, ‖A p - c • p.2‖ ≤ 3 / 4 * c := by
    intro p hp
    have h1 := T.close p hp
    have h2 := hclose _ (haK p hp)
    have h3 := hclose _ (haK _ (hneg p hp))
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
      ContinuousOn F Q → Continuous fun x => θ x • F (P x) := by
    intro κ _ F hF
    obtain ⟨M, hM⟩ := hQc.exists_bound_of_continuousOn hF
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
      have hP : ContinuousAt P x := ((hθ.continuousAt.inv₀ hx).smul hy.continuousAt).prodMk
        ((hμ.continuousAt.inv₀ hμ0).smul hz.continuousAt)
      have hPw : Filter.Tendsto P (nhds x) (nhdsWithin (P x) Q) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hP, ?_⟩
        filter_upwards [hθ.continuousAt.eventually_ne hx] with x' hx' using hPQ x' hx'
      exact hθ.continuousAt.smul ((hF (P x) (hPQ x hx)).tendsto.comp hPw)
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
    by_cases hle : ‖z x‖ ≤ θ x
    · rw [max_eq_right (by linarith), mul_zero, zero_smul, add_zero] at h1
      have hA0 : A (P x) = 0 := (smul_eq_zero.mp h1).resolve_left hθx
      exact T.ne _ hp (hinj _ (haK _ hp) _ (haK _ (hneg _ hp)) (sub_eq_zero.mp hA0)
        (sub_eq_zero.mp hD0))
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

/-- No function near `f` on `K` has an injective lift to `ℝ^(n+m-1)`. -/
theorem IsPairing.not_injective_lift {k : ℕ} (hk : n = k + 1) {f : (Fin n → ℝ) → Fin m → ℝ}
    {a : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ} {c : ℝ} {K : Set (Fin n → ℝ)}
    (T : IsPairing f K a c)
    {g : (Fin n → ℝ) → Fin m → ℝ} {h : (Fin n → ℝ) → Fin k → ℝ}
    (hg : ContinuousOn g K) (hh : ContinuousOn h K)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, g x = g y → h x = h y → x = y)
    (hclose : ∀ x ∈ K, ‖g x - f x‖ ≤ c / 8) : False := by
  exact FiberPairing.not_injective_lift hk
    ⟨T.cont_pair, T.mem, T.pos, T.ne, T.close⟩ hg hh hinj hclose

/-- **The obstruction.** If `f` satisfies the antipodal condition on
the unit sphere and `K` is a compact neighborhood of the sphere in the domain of
`f`, then no continuous function near `f` on `K` has an injective lift to
`ℝ^(n+m-1)`. -/
theorem IsAntipodal.not_injective_lift {k : ℕ} (hk : n = k + 1) {U K : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsAntipodal U f) (hKU : K ⊆ U)
    (hK : unitSphere (Fin n) ⊆ interior K) :
    ∃ ε > 0, ∀ (g : (Fin n → ℝ) → Fin m → ℝ) (h : (Fin n → ℝ) → Fin k → ℝ),
      ContinuousOn g K → ContinuousOn h K → (∀ x ∈ K, ‖g x - f x‖ < ε) →
        ¬ Set.InjOn (fun x => (g x, h x)) K := by
  obtain ⟨a, c, T⟩ := hf.exists_pairing hKU hK
  refine ⟨c / 8, by have := T.pos; positivity, fun g h hg hh hc hinj => ?_⟩
  exact T.not_injective_lift hk hg hh
    (fun x hx y hy h1 h2 => hinj hx hy (Prod.ext h1 h2)) fun x hx => (hc x hx).le

end MinWidthReLU
