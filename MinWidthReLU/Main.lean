module

public import Mathlib
public import MinWidthReLU.LowerBound
public import MinWidthReLU.UpperLeaky

@[expose] public section

/-!
# Equality for ReLU and leaky ReLU
-/

namespace MinWidthReLU

theorem minWidth_le {σ : ℝ → ℝ} {n m w : ℕ} (h : IsUniversalWidth σ n m w) :
    minWidth σ n m ≤ w := iInf₂_le w h

theorem monotone_relu : Monotone relu := fun _ _ h => max_le_max_right 0 h

theorem monotone_leakyRelu {a : ℝ} (ha : 0 < a) : Monotone (leakyRelu a) := fun _ _ h =>
  max_le_max h (mul_le_mul_of_nonneg_left h ha.le)

theorem minWidth_eq {σ : ℝ → ℝ} (hσ : Continuous σ) (hmono : Monotone σ) {n m : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hR : m ≤ R n) (hU : IsUniversalWidth σ n m (n + m)) :
    minWidth σ n m = ((n + m : ℕ) : ℕ∞) := by
  refine le_antisymm (minWidth_le hU) ?_
  have := lower_bound n m hn hm σ hσ (Or.inl hmono)
  rwa [min_eq_left hR] at this

end MinWidthReLU
