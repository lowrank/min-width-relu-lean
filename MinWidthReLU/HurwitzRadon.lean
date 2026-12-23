module

public import Mathlib

@[expose] public section

/-!
# Radon-Hurwitz families

For every `e = (2a+1) 2^(4b+c)` with `0 ≤ c ≤ 3` we construct `8b + 2^c - 1`
pairwise anticommuting skew-symmetric real `e × e` matrices with square `-1`.
The building blocks are products of sign changes and shifts on `(ℤ/2)^k`.
-/

namespace MinWidthReLU

open Matrix Kronecker

/-- Pairwise anticommuting skew-symmetric matrices with square `-1`. -/
structure IsClifford {ι κ : Type*} [Fintype ι] [DecidableEq ι] (K : κ → Matrix ι ι ℝ) : Prop where
  skew : ∀ a, (K a)ᵀ = -K a
  sq : ∀ a, K a * K a = -1
  anti : ∀ a b, a ≠ b → K a * K b = -(K b * K a)

/-- The sign character of `ℤ/2`. -/
def sgn (u : ZMod 2) : ℝ := if u = 0 then 1 else -1

theorem sgn_add (u v : ZMod 2) : sgn (u + v) = sgn u * sgn v := by
  have h : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h u with rfl | rfl <;> rcases h v with rfl | rfl <;> simp [sgn, h2]

theorem sgn_one : sgn 1 = -1 := by simp [sgn]
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

section Pauli

variable {k : ℕ}

/-- The signed shift `e_y ↦ (-1)^(b·y) e_(y+a)` on functions on `(ℤ/2)^k`. -/
def pauli (p : (Fin k → ZMod 2) × (Fin k → ZMod 2)) :
    Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℝ :=
  Matrix.of fun x y => if x = y + p.1 then sgn (p.2 ⬝ᵥ y) else 0

theorem add_self_zmod (a : Fin k → ZMod 2) : a + a = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (a i)

theorem pauli_mul (p q : (Fin k → ZMod 2) × (Fin k → ZMod 2)) :
    pauli p * pauli q = sgn (p.2 ⬝ᵥ q.1) • pauli (p + q) := by
  ext x z
  simp only [Matrix.mul_apply, pauli, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (z + q.1)]
  · by_cases h : x = z + q.1 + p.1
    · have h' : x = z + (p + q).1 := by rw [h, Prod.fst_add]; abel
      rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h', dotProduct_add, Prod.snd_add, add_dotProduct,
        sgn_add, sgn_add]
      ring
    · have h' : ¬ x = z + (p + q).1 := fun e => h (by rw [e, Prod.fst_add]; abel)
      rw [ite_eq_right h, ite_eq_right h']; simp
  · intro y _ hy; rw [ite_eq_right hy, mul_zero]
  · simp

theorem pauli_transpose (p : (Fin k → ZMod 2) × (Fin k → ZMod 2)) :
    (pauli p)ᵀ = sgn (p.2 ⬝ᵥ p.1) • pauli p := by
  ext x y
  simp only [Matrix.transpose_apply, pauli, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have key : y = x + p.1 ↔ x = y + p.1 := by
    constructor <;> rintro rfl <;> rw [add_assoc, add_self_zmod, add_zero]
  by_cases h : x = y + p.1
  · rw [ite_eq_left h, ite_eq_left (key.mpr h), h, dotProduct_add, sgn_add]; ring
  · rw [ite_eq_right h, ite_eq_right fun e => h (key.mp e)]; simp

theorem pauli_zero : pauli (0 : (Fin k → ZMod 2) × (Fin k → ZMod 2)) = 1 := by
  ext x y; simp [pauli, Matrix.one_apply, sgn_zero]

theorem pauli_sq (p : (Fin k → ZMod 2) × (Fin k → ZMod 2)) :
    pauli p * pauli p = sgn (p.2 ⬝ᵥ p.1) • 1 := by
  rw [pauli_mul, ← pauli_zero]
  congr 2
  exact Prod.ext (add_self_zmod _) (add_self_zmod _)

theorem pauli_anti {p q : (Fin k → ZMod 2) × (Fin k → ZMod 2)}
    (h : p.2 ⬝ᵥ q.1 + q.2 ⬝ᵥ p.1 = 1) : pauli p * pauli q = -(pauli q * pauli p) := by
  have h1 : p.2 ⬝ᵥ q.1 = 1 + q.2 ⬝ᵥ p.1 := by
    rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [pauli_mul, pauli_mul, h1, sgn_add, sgn_one, add_comm q p]
  simp

theorem isClifford_pauli {κ : Type*} (p : κ → (Fin k → ZMod 2) × (Fin k → ZMod 2))
    (h1 : ∀ a, (p a).2 ⬝ᵥ (p a).1 = 1)
    (h2 : ∀ a b, a ≠ b → (p a).2 ⬝ᵥ (p b).1 + (p b).2 ⬝ᵥ (p a).1 = 1) :
    IsClifford fun a => pauli (p a) where
  skew a := by rw [pauli_transpose, h1, sgn_one, neg_one_smul]
  sq a := by rw [pauli_sq, h1, sgn_one, neg_one_smul]
  anti a b hab := pauli_anti (h2 a b hab)

/-- Binary digits, as a vector over `ℤ/2`. -/
def bits (k c : ℕ) : Fin k → ZMod 2 := fun i => if c.testBit i then 1 else 0

/-- A pair of bit vectors from a pair of numbers. -/
def code (k : ℕ) (c : ℕ × ℕ) : (Fin k → ZMod 2) × (Fin k → ZMod 2) := (bits k c.1, bits k c.2)

end Pauli

/-- There is a Clifford family of `r` matrices of size `N`. -/
def HasClifford (N r : ℕ) : Prop := ∃ K : Fin r → Matrix (Fin N) (Fin N) ℝ, IsClifford K

theorem HasClifford.of {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {K : κ → Matrix ι ι ℝ} (h : IsClifford K) {N r : ℕ} (hN : Fintype.card ι = N)
    (hr : Fintype.card κ = r) : HasClifford N r := by
  let e := Fintype.equivFinOfCardEq hN
  let e' := Fintype.equivFinOfCardEq hr
  refine ⟨fun a => (K (e'.symm a)).submatrix e.symm e.symm, ?_, ?_, ?_⟩
  · intro a; rw [Matrix.transpose_submatrix, h.skew]; rfl
  · intro a
    rw [Matrix.submatrix_mul_equiv, h.sq]
    ext i j; simp [Matrix.one_apply]
  · intro a b hab
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      h.anti _ _ fun e0 => hab (e'.symm.injective e0)]
    rfl

theorem hasClifford_one : HasClifford 1 0 :=
  ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

theorem hasClifford_two : HasClifford 2 1 :=
  HasClifford.of (isClifford_pauli (fun a : Fin 1 => code 1 (![(1, 1)] a))
    (by decide) (by decide)) (by simp) (by simp)

theorem hasClifford_four : HasClifford 4 3 :=
  HasClifford.of (isClifford_pauli (fun a : Fin 3 => code 2 (![(1, 1), (2, 3), (3, 2)] a))
    (by decide) (by decide)) (by simp) (by simp)

theorem hasClifford_eight : HasClifford 8 7 :=
  HasClifford.of (isClifford_pauli
    (fun a : Fin 7 => code 3 (![(1, 1), (2, 3), (3, 6), (4, 7), (5, 4), (6, 5), (7, 2)] a))
    (by decide) (by decide)) (by simp) (by simp)

theorem neg_kron {l m : Type*} (A : Matrix l l ℝ) (B : Matrix m m ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp [Matrix.kroneckerMap_apply]

theorem kron_neg {l m : Type*} (A : Matrix l l ℝ) (B : Matrix m m ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext; simp [Matrix.kroneckerMap_apply]

theorem HasClifford.mul {N r : ℕ} (h : HasClifford N r) (q : ℕ) : HasClifford (N * q) r := by
  obtain ⟨K, hK⟩ := h
  have : IsClifford fun a => K a ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ) := by
    refine ⟨fun a => ?_, fun a => ?_, fun a b hab => ?_⟩
    · rw [← Matrix.kroneckerMap_transpose, hK.skew, Matrix.transpose_one, neg_kron]
    · rw [← Matrix.mul_kronecker_mul, hK.sq, one_mul, neg_kron,
        Matrix.one_kronecker_one]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hK.anti a b hab, one_mul,
        neg_kron]
  exact .of this (by simp) (by simp)

/-- The eight generators in size 16. -/
def gen16 (a : Fin 8) : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) :=
  code 4 (![(1, 1), (2, 3), (3, 6), (4, 7), (5, 4), (6, 5), (7, 10), (15, 2)] a)

/-- The symmetric involution anticommuting with all of `gen16`. -/
def vol16 : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) := code 4 (15, 10)

theorem HasClifford.step {N r : ℕ} (h : HasClifford N r) : HasClifford (N * 16) (r + 8) := by
  obtain ⟨K, hK⟩ := h
  have hE : IsClifford fun a => pauli (gen16 a) := isClifford_pauli _ (by decide) (by decide)
  have hv : vol16.2 ⬝ᵥ vol16.1 = 0 := by decide
  have hvT : (pauli vol16)ᵀ = pauli vol16 := by rw [pauli_transpose, hv, sgn_zero, one_smul]
  have hv2 : pauli vol16 * pauli vol16 = 1 := by rw [pauli_sq, hv, sgn_zero, one_smul]
  have hvE : ∀ a, pauli vol16 * pauli (gen16 a) = -(pauli (gen16 a) * pauli vol16) :=
    fun a => pauli_anti (by revert a; decide)
  have : IsClifford (Sum.elim (fun a => K a ⊗ₖ pauli vol16)
      (fun a => (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ pauli (gen16 a))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · rw [← Matrix.kroneckerMap_transpose, hK.skew, hvT, neg_kron]
      · rw [← Matrix.kroneckerMap_transpose, hE.skew, Matrix.transpose_one, kron_neg]
    · rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · rw [← Matrix.mul_kronecker_mul, hK.sq, hv2, neg_kron, Matrix.one_kronecker_one]
      · rw [← Matrix.mul_kronecker_mul, hE.sq, one_mul, kron_neg,
          Matrix.one_kronecker_one]
    · rintro (a | a) (b | b) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      · rw [hK.anti a b fun e => hab (congrArg _ e), neg_kron]
      · rw [hvE, one_mul, mul_one, kron_neg]
      · rw [hvE, one_mul, mul_one, kron_neg, neg_neg]
      · rw [hE.anti a b fun e => hab (congrArg _ e), kron_neg]
  exact .of this (by simp) (by simp)

theorem HasClifford.steps {N r : ℕ} (h : HasClifford N r) (b : ℕ) :
    HasClifford (N * 16 ^ b) (r + 8 * b) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have := ih.step
    rwa [mul_assoc, ← pow_succ, add_assoc, ← Nat.mul_succ] at this

/-- The Radon-Hurwitz construction. -/
theorem hasClifford_radonHurwitz (e : ℕ) :
    HasClifford e (8 * (padicValNat 2 e / 4) + 2 ^ (padicValNat 2 e % 4) - 1) := by
  set v := padicValNat 2 e with hv
  obtain ⟨q, hq⟩ : 2 ^ v ∣ e := pow_padicValNat_dvd
  have hbase : HasClifford (2 ^ (v % 4)) (2 ^ (v % 4) - 1) := by
    have : v % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases v % 4
    · exact hasClifford_one
    · exact hasClifford_two
    · exact hasClifford_four
    · exact hasClifford_eight
  have h := (hbase.steps (v / 4)).mul q
  have h1 : 2 ^ (v % 4) * 16 ^ (v / 4) * q = e := by
    rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, Nat.mod_add_div, ← hq]
  have h2 : 2 ^ (v % 4) - 1 + 8 * (v / 4) = 8 * (v / 4) + 2 ^ (v % 4) - 1 := by
    have := Nat.one_le_two_pow (n := v % 4); omega
  rwa [h1, h2] at h

/-- `m` linear maps `u ↦ (P_α u, b_α · u)` from `ℝ^n` to `ℝ^(n+1)` whose values at
every unit vector are orthonormal. -/
def HasFrame (n m : ℕ) : Prop :=
  ∃ (P : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → Fin n → ℝ), ∀ u α β,
    (P α *ᵥ u) ⬝ᵥ (P β *ᵥ u) + (b α ⬝ᵥ u) * (b β ⬝ᵥ u) = if α = β then u ⬝ᵥ u else 0

/-- Orthogonal matrices with orthogonal values. -/
theorem HasClifford.exists_orthogonal {e r : ℕ} (h : HasClifford e r) :
    ∃ J : Fin (r + 1) → Matrix (Fin e) (Fin e) ℝ, ∀ x α β,
      (J α *ᵥ x) ⬝ᵥ (J β *ᵥ x) = if α = β then x ⬝ᵥ x else 0 := by
  obtain ⟨K, hK⟩ := h
  have h1 : ∀ a x y, (K a *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ (K a *ᵥ y)) := by
    intro a x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.skew, Matrix.neg_mulVec,
      neg_dotProduct, neg_neg]
  have h2 : ∀ a x, (K a *ᵥ x) ⬝ᵥ x = 0 := fun a x => by
    have := h1 a x x
    rw [dotProduct_comm x] at this; linarith
  refine ⟨Fin.cons 1 K, fun x α β => ?_⟩
  refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
  · simp
  · rw [Fin.cons_zero, Fin.cons_succ, Matrix.one_mulVec, dotProduct_comm, h2,
      ite_eq_right (Fin.succ_ne_zero b).symm]
  · rw [Fin.cons_zero, Fin.cons_succ, Matrix.one_mulVec, h2, ite_eq_right (Fin.succ_ne_zero a)]
  · rw [Fin.cons_succ, Fin.cons_succ]
    by_cases hab : a = b
    · subst hab
      rw [h1, Matrix.mulVec_mulVec, hK.sq, ite_eq_left rfl, Matrix.neg_mulVec, Matrix.one_mulVec,
        dotProduct_neg, neg_neg]
    · rw [ite_eq_right fun e => hab (Fin.succ_injective _ e)]
      have h3 := h1 a x (K b *ᵥ x)
      have h4 := h1 b x (K a *ᵥ x)
      rw [Matrix.mulVec_mulVec] at h3 h4
      rw [hK.anti a b hab, Matrix.neg_mulVec, dotProduct_neg] at h3
      rw [dotProduct_comm (K b *ᵥ x)] at h4
      linarith

theorem HasFrame.mono {n m m' : ℕ} (h : HasFrame n m) (hm : m' ≤ m) : HasFrame n m' := by
  obtain ⟨P, b, h⟩ := h
  refine ⟨fun α => P (Fin.castLE hm α), fun α => b (Fin.castLE hm α), fun u α β => ?_⟩
  rw [h]; simp [(Fin.castLE_injective hm).eq_iff]

theorem HasClifford.hasFrame {n r : ℕ} (h : HasClifford n r) : HasFrame n (r + 1) := by
  obtain ⟨J, hJ⟩ := h.exists_orthogonal
  exact ⟨J, 0, fun u α β => by simp [hJ]⟩

theorem HasClifford.hasFrame_succ {n r : ℕ} (h : HasClifford (n + 1) r) :
    HasFrame n (r + 1) := by
  obtain ⟨J, hJ⟩ := h.exists_orthogonal
  refine ⟨fun α => (J α).submatrix Fin.castSucc Fin.castSucc,
    fun α i => J α (Fin.last n) i.castSucc, fun u α β => ?_⟩
  have h1 := hJ (Fin.snoc u 0) α β
  have h2 : ∀ γ i, (J γ *ᵥ (Fin.snoc u 0 : Fin (n + 1) → ℝ)) i =
      ∑ j : Fin n, J γ i j.castSucc * u j := by
    intro γ i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  rw [dotProduct, Fin.sum_univ_castSucc] at h1
  simp only [h2] at h1
  have h3 : (Fin.snoc u 0 : Fin (n + 1) → ℝ) ⬝ᵥ (Fin.snoc u 0 : Fin (n + 1) → ℝ) = u ⬝ᵥ u := by
    simp [dotProduct, Fin.sum_univ_castSucc]
  rw [h3] at h1
  simpa [dotProduct, Matrix.mulVec] using h1

end MinWidthReLU
