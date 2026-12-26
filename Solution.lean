module

public import MinWidthReLU

@[expose] public section

/-!
# Proofs of Theorem 1.1 and the threshold bounds

The statements agree with those in `Challenge.lean`. The definitions come from
`MinWidthReLU.Defs`. The declared threshold theorems are re-exported from
`Threshold`, `LogLower`, `GeneralPositionUpper`, `EmbeddedApproximation`,
`ThresholdBounds`, `ThresholdLiminf`, `ThresholdComparison`, and `SmoothNetworkLift`
through the public import above.
-/

namespace MinWidthReLU

/-- **Theorem 1.1, lower bound**, for every continuous monotone activation
(nondecreasing or nonincreasing). -/
theorem minWidth_lower_bound (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (σ : ℝ → ℝ) (hσ : Continuous σ) (hmono : Monotone σ ∨ Antitone σ) :
    ((n + min m (R n) : ℕ) : ℕ∞) ≤ minWidth σ n m :=
  lower_bound n m hn hm σ hσ hmono

/-- **Theorem 1.1, equality for ReLU.** -/
theorem minWidth_relu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n) :
    minWidth relu n m = ((n + m : ℕ) : ℕ∞) :=
  minWidth_eq continuous_relu monotone_relu hn hm hR (isUniversalWidth_relu (by omega))

/-- **Theorem 1.1, equality for leaky ReLU** with any slope `0 < a < 1`. -/
theorem minWidth_leakyRelu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    minWidth (leakyRelu a) n m = ((n + m : ℕ) : ℕ∞) :=
  minWidth_eq (continuous_leakyRelu a) (monotone_leakyRelu ha₀) hn hm hR
    (isUniversalWidth_leakyRelu ha₀ ha₁ (by omega))

end MinWidthReLU
