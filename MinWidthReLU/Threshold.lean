module

public import MinWidthReLU.Main

@[expose] public section

namespace MinWidthReLU

/-- First positive output dimension where the ReLU width is strictly below
the input dimension plus the output dimension. The empty infimum is infinity. -/
noncomputable def firstSaving (d : ℕ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : 0 < r ∧ minWidth relu d r < ((d + r : ℕ) : ℕ∞)), (r : ℕ∞)

theorem firstSaving_le_of_lt {d r : ℕ} (hr : 0 < r)
    (hs : minWidth relu d r < ((d + r : ℕ) : ℕ∞)) : firstSaving d ≤ r :=
  iInf₂_le r ⟨hr, hs⟩

theorem le_firstSaving_iff {d b : ℕ} : (b : ℕ∞) ≤ firstSaving d ↔
    ∀ r, 0 < r → r < b → ((d + r : ℕ) : ℕ∞) ≤ minWidth relu d r := by
  constructor
  · intro hb r hr hlt
    by_contra! h
    exact (ENat.natCast_lt_natCast.mpr hlt).not_ge (hb.trans (firstSaving_le_of_lt hr h))
  · intro h
    refine le_iInf₂ fun r ⟨hr, hs⟩ => ENat.natCast_le_natCast.mpr ?_
    by_contra! hlt
    exact hs.not_ge (h r hr hlt)

theorem minWidth_ge_of_nonuniversal {σ : ℝ → ℝ} {d r b : ℕ}
    (h : ¬ IsUniversalWidth σ d r b) : ((b + 1 : ℕ) : ℕ∞) ≤ minWidth σ d r := by
  refine le_iInf₂ fun w hw => ENat.natCast_le_natCast.mpr ?_
  by_contra! hlt
  exact h (hw.mono (by omega))

/-- Threshold consequence of the formalized Hurwitz–Radon lower bound. -/
theorem radonHurwitz_le_firstSaving {d : ℕ} (hd : 2 ≤ d) :
    ((R d + 1 : ℕ) : ℕ∞) ≤ firstSaving d := by
  refine le_firstSaving_iff.mpr fun r hr hlt => ?_
  exact (minWidth_eq continuous_relu monotone_relu hd hr (by omega)
    (isUniversalWidth_relu (by omega))).ge

theorem twice_exponent_le_radonHurwitz (k : ℕ) : 2 * k ≤ radonHurwitz (2 ^ k) := by
  rw [radonHurwitz, padicValNat.prime_pow]
  have hm := Nat.mod_lt k (by decide : 0 < 4)
  have hd := Nat.mod_add_div k 4
  interval_cases h : k % 4 <;> simp_all <;> omega

/-- A stronger logarithmic estimate on the two families adjacent to powers of two. -/
theorem dyadic_le_firstSaving {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ firstSaving (2 ^ k) ∧
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ firstSaving (2 ^ k - 1) := by
  have hp : 4 ≤ 2 ^ k := (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 2 ^ 2 ≤ 2 ^ k)
  have h := twice_exponent_le_radonHurwitz k
  constructor
  · apply le_trans _ (radonHurwitz_le_firstSaving (by omega : 2 ≤ 2 ^ k))
    apply ENat.natCast_le_natCast.mpr
    exact Nat.succ_le_succ (h.trans (le_max_left _ _))
  · apply le_trans _ (radonHurwitz_le_firstSaving (by omega : 2 ≤ 2 ^ k - 1))
    apply ENat.natCast_le_natCast.mpr
    apply Nat.succ_le_succ
    unfold R
    have e : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    rw [e]
    exact h.trans (le_max_right _ _)

end MinWidthReLU
