module

public import Mathlib

@[expose] public section

/-!
# Division with remainder by a deformed grid ideal

For `g_j(s) = ∏_{k<d} (X_j - k) + s h_j` with `deg h_j ≤ d`, every polynomial of
bounded degree is, modulo the `g_j(s)`, a combination of the monomials with all
exponents `< d`, with coefficients that are rational functions of `s`.
-/

namespace MinWidthReLU

open MvPolynomial Module

variable {n d : ℕ}

/-- The polynomial `∏_{k<d} (X_j - k)`. -/
noncomputable def grid (d : ℕ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∏ k ∈ Finset.range d, (X j - C (k : ℝ))

theorem grid_sub_le (d : ℕ) (j : Fin n) :
    (grid (d + 1) j - X j ^ (d + 1)).totalDegree ≤ d := by
  induction d with
  | zero => simp [grid]
  | succ d ih =>
    have : grid (d + 1 + 1) j - X j ^ (d + 1 + 1) =
        (grid (d + 1) j - X j ^ (d + 1)) * X j - (((d + 1 : ℕ) : ℝ)) • grid (d + 1) j := by
      rw [grid, Finset.prod_range_succ, ← grid, MvPolynomial.smul_eq_C_mul]; ring
    have hg : (grid (d + 1) j).totalDegree ≤ d + 1 := by
      have : grid (d + 1) j = (grid (d + 1) j - X j ^ (d + 1)) + X j ^ (d + 1) := by ring
      rw [this]
      refine (totalDegree_add _ _).trans (max_le (ih.trans (Nat.le_succ _)) ?_)
      simp
    rw [this]
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_smul_le _ _).trans hg))
    exact (totalDegree_mul _ _).trans (by simpa using ih)

theorem grid_totalDegree_le (d : ℕ) (j : Fin n) : (grid d j).totalDegree ≤ d := by
  cases d with
  | zero => simp [grid]
  | succ d =>
    have : grid (d + 1) j = (grid (d + 1) j - X j ^ (d + 1)) + X j ^ (d + 1) := by ring
    rw [this]
    refine (totalDegree_add _ _).trans (max_le ((grid_sub_le d j).trans (Nat.le_succ _)) ?_)
    simp

/-- The exponent vector of a box monomial. -/
noncomputable def boxExp (a : Fin n → Fin d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)

/-- Coefficients on the box, as a polynomial. -/
noncomputable def boxPoly (n d : ℕ) : ((Fin n → Fin d) → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  Fintype.linearCombination ℝ fun a => monomial (boxExp a) 1

theorem boxPoly_apply (c : (Fin n → Fin d) → ℝ) :
    boxPoly n d c = ∑ a, c a • monomial (boxExp a) (1 : ℝ) := by
  simp [boxPoly, Fintype.linearCombination_apply]

theorem boxPoly_totalDegree_le (c : (Fin n → Fin d) → ℝ) :
    (boxPoly n d c).totalDegree ≤ n * d := by
  rw [boxPoly_apply]
  refine totalDegree_finsetSum_le fun a _ => (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, boxExp a i ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => (a i).2.le
    _ = n * d := by simp

/-- `q ↦ ∑ j, g_j q_j` on tuples of polynomials of degree at most `D`. -/
noncomputable def combo (g : Fin n → MvPolynomial (Fin n) ℝ) (D : ℕ) :
    (Fin n → restrictTotalDegree (Fin n) ℝ D) →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ j, (LinearMap.mulLeft ℝ (g j)) ∘ₗ (Submodule.subtype _) ∘ₗ LinearMap.proj j

theorem combo_apply (g : Fin n → MvPolynomial (Fin n) ℝ) (D : ℕ)
    (q : Fin n → restrictTotalDegree (Fin n) ℝ D) :
    combo g D q = ∑ j, g j * (q j : MvPolynomial (Fin n) ℝ) := by
  simp [combo]

theorem combo_totalDegree_le {g : Fin n → MvPolynomial (Fin n) ℝ} {D : ℕ}
    (hg : ∀ j, (g j).totalDegree ≤ d) (hD : d ≤ D ∨ n = 0)
    (q : Fin n → restrictTotalDegree (Fin n) ℝ (D - d)) :
    (combo g (D - d) q).totalDegree ≤ D := by
  rw [combo_apply]
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  have h1 := (mem_restrictTotalDegree _ _ _).mp (q j).2
  have h2 := hg j
  rcases hD with hD | rfl
  · omega
  · exact j.elim0

theorem division_zero (hd : 0 < d) (D : ℕ) (N : ℕ) (hN : N ≤ D) :
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ N →
      ∃ c q, p = boxPoly n d c + combo (grid d) (D - d) q := by
  suffices h : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ N →
      p ∈ LinearMap.range (boxPoly n d) ⊔ LinearMap.range (combo (n := n) (grid d) (D - d)) by
    intro p hp
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨q, rfl⟩, h⟩ := Submodule.mem_sup.mp (h p hp)
    exact ⟨c, q, h.symm⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hp
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hαN : (α.sum fun _ e => e) ≤ N := (le_totalDegree hα).trans hp
  have : monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) := by simp [smul_monomial]
  rw [this]
  refine Submodule.smul_mem _ _ ?_
  by_cases hbox : ∀ i, α i < d
  · refine Submodule.mem_sup_left ⟨Pi.single (fun i => ⟨α i, hbox i⟩) 1, ?_⟩
    rw [boxPoly, Fintype.linearCombination_apply_single, one_smul]
    congr 1
    ext i; simp [boxExp]
  · push Not at hbox
    obtain ⟨j, hj⟩ := hbox
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    set β : Fin n →₀ ℕ := α - Finsupp.single j (e + 1) with hβ
    have hαβ : α = Finsupp.single j (e + 1) + β := by
      rw [hβ, add_tsub_cancel_of_le]; exact Finsupp.single_le_iff.mpr hj
    have hβN : (β.sum fun _ e => e) + (e + 1) ≤ N := by
      rw [hαβ, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hαN
      rw [Finsupp.sum_single_index rfl] at hαN; omega
    have hdβ : (monomial β (1 : ℝ)).totalDegree ≤ β.sum fun _ e => e := totalDegree_monomial_le _ _
    have hm : monomial α (1 : ℝ) = grid (e + 1) j * monomial β 1
        - (grid (e + 1) j - X j ^ (e + 1)) * monomial β 1 := by
      have : monomial α (1 : ℝ) = X j ^ (e + 1) * monomial β 1 := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← hαβ]
      rw [this]; ring
    rw [hm]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right ?_) ?_
    · refine ⟨Pi.single j ⟨monomial β 1, (mem_restrictTotalDegree _ _ _).mpr (by omega)⟩, ?_⟩
      rw [combo_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    · refine ih (N - 1) (by omega) (by omega) _ ((totalDegree_mul _ _).trans ?_)
      have := grid_sub_le e j
      omega

/-- Division with remainder by the deformed ideal, rationally in the parameter. -/
theorem exists_division (hd : 0 < d) (h : Fin n → MvPolynomial (Fin n) ℝ)
    (hh : ∀ j, (h j).totalDegree ≤ d) :
    ∃ (δ : Polynomial ℝ) (red : ℝ → MvPolynomial (Fin n) ℝ →ₗ[ℝ] ((Fin n → Fin d) → ℝ)),
      δ.eval 0 = 1 ∧
      (∀ v a, ∃ p : Polynomial ℝ, ∀ s, red s v a = p.eval s / δ.eval s) ∧
      ∀ s, δ.eval s ≠ 0 → ∀ v : MvPolynomial (Fin n) ℝ, v.totalDegree ≤ n * d + 2 →
        ∃ q : Fin n → MvPolynomial (Fin n) ℝ,
          v = boxPoly n d (red s v) + ∑ j, (grid d j + C s * h j) * q j := by
  classical
  set D := n * d + 2 with hD
  have hDd : d ≤ D ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · left; nlinarith
  set W := restrictTotalDegree (Fin n) ℝ D with hW
  have hfin : FiniteDimensional ℝ W := by infer_instance
  let Q := Fin n → restrictTotalDegree (Fin n) ℝ (D - d)
  let Φ : (((Fin n → Fin d) → ℝ) × Q) →ₗ[ℝ] W :=
    LinearMap.codRestrict W ((boxPoly n d).coprod (combo (grid d) (D - d))) (by
      intro x
      rw [LinearMap.coprod_apply]
      refine W.add_mem ((mem_restrictTotalDegree _ _ _).mpr ?_)
        ((mem_restrictTotalDegree _ _ _).mpr (combo_totalDegree_le (grid_totalDegree_le d) hDd _))
      exact (boxPoly_totalDegree_le _).trans (by omega))
  have hΦ : LinearMap.range Φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨p, hp⟩
    obtain ⟨c, q, hcq⟩ := division_zero hd D D le_rfl p ((mem_restrictTotalDegree _ _ _).mp hp)
    exact ⟨(c, q), Subtype.ext (by simpa [Φ] using hcq.symm)⟩
  obtain ⟨R, hR⟩ := Φ.exists_rightInverse_of_surjective hΦ
  have hR' : ∀ w : W, boxPoly n d (R w).1 + combo (grid d) (D - d) (R w).2 = w := by
    intro w
    have := congrArg Subtype.val (LinearMap.congr_fun hR w)
    simpa [Φ] using this
  let T : W →ₗ[ℝ] W := LinearMap.codRestrict W
    (combo h (D - d) ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ R) (fun x =>
      (mem_restrictTotalDegree _ _ _).mpr (combo_totalDegree_le hh hDd _))
  have hT : ∀ w, (T w : MvPolynomial (Fin n) ℝ) = combo h (D - d) (R w).2 := fun w => rfl
  let b := Module.finBasis ℝ W
  let M : Matrix _ _ (Polynomial ℝ) :=
    1 + (Polynomial.X : Polynomial ℝ) • (LinearMap.toMatrix b b T).map Polynomial.C
  have hM : ∀ s : ℝ, M.map (Polynomial.eval s) = LinearMap.toMatrix b b (1 + s • T) := by
    intro s
    ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul,
      Polynomial.eval_add, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, LinearMap.toMatrix_one]
    have : Polynomial.eval s ((1 : Matrix _ _ (Polynomial ℝ)) i j) = (1 : Matrix _ _ ℝ) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [this]
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  have hπ' : ∀ w : W, π w = w := fun w => LinearMap.congr_fun hπ w
  let A : ℝ → W →ₗ[ℝ] W := fun s => Matrix.toLin b b (M.adjugate.map (Polynomial.eval s))
  have hA : ∀ s w, A s w + s • T (A s w) = M.det.eval s • w := by
    intro s w
    have h1 : (M.map (Polynomial.eval s)) * (M.adjugate.map (Polynomial.eval s))
        = M.det.eval s • 1 := by
      have := congrArg (Polynomial.evalRingHom s).mapMatrix M.mul_adjugate
      rw [map_mul] at this
      refine (show _ = _ from this).trans ?_
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h2 : (1 + s • T) ∘ₗ A s = M.det.eval s • LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, ← hM, LinearMap.toMatrix_toLin, h1]
      simp
    simpa using LinearMap.congr_fun h2 w
  refine ⟨M.det, fun s => (M.det.eval s)⁻¹ • (LinearMap.fst ℝ _ _ ∘ₗ R ∘ₗ A s ∘ₗ π), ?_, ?_, ?_⟩
  · have h0 : (Polynomial.evalRingHom (0 : ℝ)) M.det = 1 := by
      rw [RingHom.map_det]
      have := hM 0
      rw [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, this]
      simp [LinearMap.toMatrix_one]
    simpa using h0
  · intro v a
    refine ⟨∑ i, ∑ j, M.adjugate i j * Polynomial.C (b.repr (π v) j * (R (b i)).1 a), fun s => ?_⟩
    have : A s (π v) = ∑ i, (∑ j, (M.adjugate i j).eval s * b.repr (π v) j) • b i := by
      simp only [A, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul, this,
      map_sum, map_smul, LinearMap.fst_apply, Finset.sum_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro s hs v hv
    set w := (M.det.eval s)⁻¹ • A s (π v) with hw
    have hvW : v ∈ W := (mem_restrictTotalDegree _ _ _).mpr hv
    have h1 : w + s • T w = ⟨v, hvW⟩ := by
      have h2 := hA s (π v)
      have h3 : π v = ⟨v, hvW⟩ := hπ' ⟨v, hvW⟩
      rw [hw, map_smul, smul_comm s, ← smul_add, h2, h3, smul_smul, inv_mul_cancel₀ hs, one_smul]
    refine ⟨fun j => (R w).2 j, ?_⟩
    have h4 := congrArg Subtype.val h1
    have h5 : (w : MvPolynomial (Fin n) ℝ) + s • combo h (D - d) (R w).2 = v := by
      rw [← hT]; simpa using h4
    rw [← hR' w] at h5
    have h6 : ((M.det.eval s)⁻¹ • (LinearMap.fst ℝ _ _ ∘ₗ R ∘ₗ A s ∘ₗ π)) v = (R w).1 := by
      simp [hw]
    rw [h6, ← h5, combo_apply, combo_apply, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]; ring

end MinWidthReLU
