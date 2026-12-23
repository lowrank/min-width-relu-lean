module

public import Mathlib
public import MinWidthReLU.BorsukUlam.OddZero

@[expose] public section

/-!
# The Borsuk-Ulam theorem

A continuous odd map from the unit sphere of `ℝ^(N+1)` to `ℝ^N` has a zero.
The proof approximates the map by odd homogeneous polynomials and uses
`exists_zero_deformed`; no homology or triangulation is involved.
-/

namespace MinWidthReLU

open MvPolynomial Finset

/-- The Euclidean unit sphere of `ι → ℝ`. -/
def unitSphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | ∑ i, x i ^ 2 = 1}

theorem isCompact_unitSphere (ι : Type*) [Fintype ι] : IsCompact (unitSphere ι) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : x i ^ 2 ≤ 1 := by
    rw [← show ∑ i, x i ^ 2 = 1 from hx]
    exact single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

theorem exists_poly_near {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : ContinuousOn f (unitSphere ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial ι ℝ, ∀ x ∈ unitSphere ι, |eval x q - f x| < ε := by
  have : CompactSpace (unitSphere ι) := isCompact_iff_compactSpace.mp (isCompact_unitSphere ι)
  let co : ι → C(unitSphere ι, ℝ) := fun i => ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let Φ : MvPolynomial ι ℝ →ₐ[ℝ] C(unitSphere ι, ℝ) := aeval co
  have hΦ : ∀ q x, Φ q x = eval x.1 q := by
    intro q x
    induction q using MvPolynomial.induction_on with
    | C a => simp [Φ]
    | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
    | mul_X p i hp => simp only [map_mul, ContinuousMap.mul_apply, hp, eval_X]; simp [Φ, co]
  have hsep : Φ.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h => hxy (Subtype.ext h)
    exact ⟨_, ⟨Φ (X i), ⟨X i, rfl⟩, rfl⟩, by simpa [hΦ] using hi⟩
  obtain ⟨⟨_, q, rfl⟩, hq⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints Φ.range hsep
      ⟨(unitSphere ι).domRestrict f, hf.domRestrict⟩ ε hε
  refine ⟨q, fun x hx => ?_⟩
  have h1 := (ContinuousMap.norm_coe_le_norm _ (⟨x, hx⟩ : unitSphere ι)).trans_lt hq
  have h2 := hΦ q ⟨x, hx⟩
  simp only [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h1
  rw [← h2]; exact h1

theorem totalDegree_aeval_le {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ ℝ) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun α hα => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (sum_le_sum fun i _ => ?_) (le_totalDegree hα)
  calc ((g i) ^ α i).totalDegree ≤ α i * (g i).totalDegree := totalDegree_pow _ _
    _ ≤ α i := by simpa using Nat.mul_le_mul_left (α i) (hg i)

/-- The odd part of `q`, made homogeneous of odd degree `d` with powers of `|x|²`. -/
noncomputable def oddHom {ι : Type*} [Fintype ι] (d : ℕ) (q : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ :=
  ∑ k ∈ (range (d + 1)).filter Odd, (∑ i, X i ^ 2) ^ ((d - k) / 2) * homogeneousComponent k q

theorem oddHom_isHomogeneous {ι : Type*} [Fintype ι] {d : ℕ} (hd : Odd d)
    (q : MvPolynomial ι ℝ) : (oddHom d q).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
  have h1 : (∑ i : ι, (X i : MvPolynomial ι ℝ) ^ 2).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2
  have h2 := (h1.pow ((d - k) / 2)).mul (homogeneousComponent_isHomogeneous k q)
  have h3 : 2 * ((d - k) / 2) + k = d := by
    have := mem_range.mp hk1
    obtain ⟨a, rfl⟩ := hd
    obtain ⟨b, rfl⟩ := hk2
    omega
  rwa [h3] at h2

theorem eval_smul_of_isHomogeneous {ι : Type*} {q : MvPolynomial ι ℝ} {k : ℕ}
    (hq : q.IsHomogeneous k) (c : ℝ) (x : ι → ℝ) :
    eval (c • x) q = c ^ k * eval x q := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  have h1 : ∑ i ∈ α.support, α i = k := by
    have := hq (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, h1]
  ring

theorem eval_oddHom {ι : Type*} [Fintype ι] {d : ℕ} (q : MvPolynomial ι ℝ)
    (hq : q.totalDegree ≤ d) {x : ι → ℝ} (hx : x ∈ unitSphere ι) :
    eval x (oddHom d q) = (eval x q - eval (-x) q) / 2 := by
  have hsum : ∀ y, eval y q = ∑ k ∈ range (d + 1), eval y (homogeneousComponent k q) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [map_sum]
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [homogeneousComponent_eq_zero _ _ (by simpa using hk), map_zero]
  have h1 : ∑ i, x i ^ 2 = 1 := hx
  rw [hsum x, hsum (-x), ← sum_sub_distrib, sum_div, oddHom, map_sum, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have hneg : eval (-x) (homogeneousComponent k q) =
      (-1) ^ k * eval x (homogeneousComponent k q) := by
    rw [← eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous k q)]; simp
  rw [hneg]
  split_ifs with hk
  · simp [h1, hk.neg_one_pow]
  · simp [(Nat.not_odd_iff_even.mp hk).neg_one_pow]

/-- **Borsuk-Ulam**, in the coordinates `Fin`. -/
theorem borsuk_ulam_fin (n : ℕ) (f : (Fin (n + 1) → ℝ) → Fin n → ℝ)
    (hf : ContinuousOn f (unitSphere (Fin (n + 1))))
    (hodd : ∀ x ∈ unitSphere (Fin (n + 1)), f (-x) = -f x) :
    ∃ x ∈ unitSphere (Fin (n + 1)), f x = 0 := by
  classical
  by_contra! hne
  have hS : (unitSphere (Fin (n + 1))).Nonempty :=
    ⟨Pi.single 0 1, by simp [unitSphere, Pi.single_apply]⟩
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_unitSphere (Fin (n + 1))).exists_isMinOn hS hf.norm
  set ε := ‖f x0‖ with hεd
  have hε : 0 < ε := norm_pos_iff.mpr (hne x0 hx0)
  have hεle : ∀ x ∈ unitSphere (Fin (n + 1)), ε ≤ ‖f x‖ := fun x hx => hmin hx
  choose q hq using fun j : Fin n =>
    exists_poly_near ((continuousOn_pi.mp hf) j) (half_pos hε)
  obtain ⟨d, hd, hqd⟩ : ∃ d, Odd d ∧ ∀ j, (q j).totalDegree ≤ d :=
    ⟨2 * (∑ j, (q j).totalDegree) + 1, ⟨_, rfl⟩, fun j => by
      have := single_le_sum (f := fun j => (q j).totalDegree) (fun _ _ => Nat.zero_le _)
        (mem_univ j)
      omega⟩
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ := Fin.cons 1 X
  let h : Fin n → MvPolynomial (Fin n) ℝ := fun j => aeval g (oddHom d (q j))
  have hh : ∀ j, (h j).totalDegree ≤ d := fun j => by
    refine (totalDegree_aeval_le g (fun i => ?_) _).trans
      (oddHom_isHomogeneous hd (q j)).totalDegree_le
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [g]
    · simp [g]
  have hhe : ∀ j z, eval z (h j) = eval (Fin.cons 1 z : Fin (n + 1) → ℝ) (oddHom d (q j)) := by
    intro j z
    have : (eval z).comp (aeval g : _ →ₐ[ℝ] _).toRingHom =
        eval (Fin.cons 1 z : Fin (n + 1) → ℝ) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [g]
    exact RingHom.congr_fun this _
  obtain ⟨δ, hδ, hz⟩ := exists_zero_deformed hd h hh
  set K : ℝ := ∏ k ∈ range d, (1 + (k : ℝ)) with hK
  have hK0 : 0 < K := prod_pos fun k _ => by positivity
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 2 * K / ε < s ∧ δ.eval s ≠ 0 := by
    have hinf : (Set.Ioi (2 * K / ε)).Infinite := Set.Ioi_infinite _
    obtain ⟨s, hs, hs'⟩ := (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hδ)).nonempty
    exact ⟨s, hs, hs'⟩
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs1
  obtain ⟨z, hz⟩ := hz s hs2
  set v : Fin (n + 1) → ℝ := Fin.cons 1 z with hv
  set r : ℝ := Real.sqrt (∑ i, v i ^ 2) with hr
  have hsq : 1 ≤ ∑ i, v i ^ 2 := by
    rw [Fin.sum_univ_succ]
    have : 0 ≤ ∑ i : Fin n, v i.succ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [hv, Fin.cons_zero, one_pow] at this ⊢; linarith
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hsq
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (by linarith)
  have hvr : ∀ i, |v i| ≤ r := fun i => Real.abs_le_sqrt
    (single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  set y : Fin (n + 1) → ℝ := r⁻¹ • v with hy
  have hyS : y ∈ unitSphere (Fin (n + 1)) := by
    change ∑ i, y i ^ 2 = 1
    simp only [hy, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, ← hr2]
    field_simp
  have hyS' : -y ∈ unitSphere (Fin (n + 1)) := by
    have : ∑ i, y i ^ 2 = 1 := hyS
    change ∑ i, (-y) i ^ 2 = 1
    simpa using this
  refine (hεle y hyS).not_gt ((pi_norm_lt_iff hε).mpr fun j => ?_)
  have h1 : |eval y (oddHom d (q j))| < ε / 2 := by
    rw [hy, eval_smul_of_isHomogeneous (oddHom_isHomogeneous hd (q j)), ← hhe]
    have h2 : eval z (h j) = -(s⁻¹ * ∏ k ∈ range d, (z j - k)) := by
      have := hz j
      field_simp
      linarith
    have h3 : |∏ k ∈ range d, (z j - k)| ≤ r ^ d * K := by
      rw [abs_prod, hK]
      calc ∏ k ∈ range d, |z j - k| ≤ ∏ k ∈ range d, (r * (1 + k)) := by
            refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
            have h4 : |z j| ≤ r := by simpa [hv] using hvr j.succ
            have h5 : |z j - k| ≤ |z j| + k := by
              simpa using abs_sub (z j) (k : ℝ)
            have : (k : ℝ) ≤ r * k := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
            nlinarith
        _ = _ := by rw [prod_mul_distrib]; simp
    rw [h2, abs_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hs0), inv_pow,
      abs_of_pos (inv_pos.mpr (pow_pos hr0 d))]
    calc (r ^ d)⁻¹ * (s⁻¹ * |∏ k ∈ range d, (z j - k)|)
        ≤ (r ^ d)⁻¹ * (s⁻¹ * (r ^ d * K)) := by gcongr
      _ = K / s := by field_simp
      _ < ε / 2 := by
        rw [div_lt_iff₀ hε] at hs1
        rw [div_lt_iff₀ hs0]; linarith
  rw [eval_oddHom _ (hqd j) hyS] at h1
  have h2 := hq j y hyS
  have h3 := hq j (-y) hyS'
  rw [hodd y hyS, Pi.neg_apply] at h3
  rw [Real.norm_eq_abs]
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Borsuk-Ulam**: an odd continuous map from the unit sphere of `ℝ^ι` to `ℝ^κ`,
where `|ι| = |κ| + 1`, has a zero. -/
theorem borsuk_ulam {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ + 1) (f : (ι → ℝ) → κ → ℝ)
    (hf : ContinuousOn f (unitSphere ι)) (hodd : ∀ x ∈ unitSphere ι, f (-x) = -f x) :
    ∃ x ∈ unitSphere ι, f x = 0 := by
  let e : ι ≃ Fin (Fintype.card κ + 1) := Fintype.equivFinOfCardEq hcard
  let e' : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : ∀ x : Fin (Fintype.card κ + 1) → ℝ,
      x ∈ unitSphere (Fin (Fintype.card κ + 1)) → x ∘ e ∈ unitSphere ι := by
    intro x hx
    exact (e.sum_comp fun i => x i ^ 2).trans hx
  obtain ⟨x, hx, h0⟩ := borsuk_ulam_fin (Fintype.card κ) (fun x j => f (x ∘ e) (e'.symm j))
    (by
      refine continuousOn_pi.mpr fun j => ?_
      exact (continuousOn_pi.mp hf (e'.symm j)).comp
        (f := fun x : Fin (Fintype.card κ + 1) → ℝ => x ∘ e) (by fun_prop) hmem)
    (by
      intro x hx; funext j
      exact congrFun (hodd _ (hmem x hx)) _)
  refine ⟨x ∘ e, hmem x hx, funext fun k => ?_⟩
  simpa using congrFun h0 (e' k)

end MinWidthReLU
