module

public import MinWidthReLU.LogLower

@[expose] public section

namespace MinWidthReLU

/-- A saving at the first output count persists at every larger count. -/
theorem firstSaving_le_iff_saved {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    firstSaving d ≤ r ↔ minWidth relu d r < ((d+r : ℕ) : ℕ∞) := by
  refine ⟨fun h ↦ ?_,firstSaving_le_of_lt hr⟩
  by_contra! hfull
  have hob : ¬ IsUniversalWidth relu d r (d+r-1) := fun hu =>
    (ENat.natCast_lt_natCast.mpr (show d+r-1 < d+r by omega)).not_ge (hfull.trans (minWidth_le hu))
  have hnext : ((r+1 : ℕ) : ℕ∞) ≤ firstSaving d :=
    le_firstSaving_iff.mpr fun k hk hkr =>
      (full_width_below_obstruction hd hk (by omega) hob).ge
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self r)).not_ge (hnext.trans h)

/-- The antipodal and periodic lower bounds can be taken together. -/
theorem combined_threshold_lower (topology : PeriodicObstructions) {d : ℕ} (hd : 192 ≤ d) :
    ((max (R d + 1) (2 * Nat.log 3 (d/64) + 3) : ℕ) : ℕ∞) ≤ firstSaving d := by
  rcases le_total (R d + 1) (2 * Nat.log 3 (d/64) + 3) with h | h
  · rw [max_eq_right h]; exact logarithmic_le_firstSaving topology hd
  · rw [max_eq_left h]; exact radonHurwitz_le_firstSaving (by omega)

/-- On the residues 1,2 modulo four the antipodal frame gives just two outputs. -/
theorem radon_cutoff_one_two {d : ℕ} (h : d % 4 = 1 ∨ d % 4 = 2) : R d = 2 := by
  have odd (n : ℕ) (hn : ¬ 2 ∣ n) : radonHurwitz n = 1 := by
    simp [radonHurwitz,padicValNat.eq_zero_of_not_dvd hn]
  have twice (n : ℕ) (hn : n % 4 = 2) : radonHurwitz n = 2 := by
    have h₂ : ¬ 2 ∣ (n/2) := by omega
    have he : n = 2*(n/2) := by omega
    have hval : padicValNat 2 n = 1 := by
      conv_lhs => rw [he]
      rw [padicValNat.mul (by decide) (by omega),padicValNat.eq_zero_of_not_dvd h₂]
      norm_num
    simp [radonHurwitz,hval]
  rcases h with h | h
  · rw [R,odd d (by omega),twice (d+1) (by omega)]; decide
  · rw [R,twice d h,odd (d+1) (by omega)]; decide

end MinWidthReLU
