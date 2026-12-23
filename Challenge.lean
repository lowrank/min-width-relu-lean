module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Minimal width for uniform approximation by ReLU networks

Statement of Theorem 1.1 of Y. Zhong and J. Zhou, *Minimal width for uniform
approximation by ReLU networks via antipodal coincidences*.
-/

namespace MinWidthReLU

/-- `ℝ^n` with the Euclidean norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `σ` applied to every coordinate. -/
noncomputable def coordwise (σ : ℝ → ℝ) {k : ℕ} (x : E k) : E k :=
  WithLp.toLp 2 fun i => σ (x i)

/-- `IsHidden σ w n k g`: the map `g : ℝ^n → ℝ^k` is the output of the last of
one or more hidden layers, each with at most `w` neurons. Biases are allowed. -/
inductive IsHidden (σ : ℝ → ℝ) (w n : ℕ) : (k : ℕ) → (E n → E k) → Prop
  | first {k : ℕ} (hk : k ≤ w) (A : E n →ᵃ[ℝ] E k) :
      IsHidden σ w n k fun x => coordwise σ (A x)
  | next {k l : ℕ} {g : E n → E k} (hg : IsHidden σ w n k g) (hl : l ≤ w)
      (A : E k →ᵃ[ℝ] E l) :
      IsHidden σ w n l fun x => coordwise σ (A (g x))

/-- `F : ℝ^n → ℝ^m` is a fully connected network of arbitrary depth, with at
least one hidden layer, whose hidden layers have width at most `w`. -/
def IsNetwork (σ : ℝ → ℝ) (w : ℕ) {n m : ℕ} (F : E n → E m) : Prop :=
  ∃ (k : ℕ) (g : E n → E k) (A : E k →ᵃ[ℝ] E m),
    IsHidden σ w n k g ∧ F = fun x => A (g x)

/-- Networks of width at most `w` are uniformly dense in `C(K, ℝ^m)` for every
compact `K ⊆ ℝ^n`. -/
def IsUniversalWidth (σ : ℝ → ℝ) (n m w : ℕ) : Prop :=
  ∀ K : Set (E n), IsCompact K → ∀ f : E n → E m, ContinuousOn f K →
    ∀ ε > 0, ∃ F : E n → E m, IsNetwork σ w F ∧ ∀ x ∈ K, ‖F x - f x‖ < ε

/-- The minimal width `W_σ(n,m)`, equal to `⊤` if no finite width suffices. -/
noncomputable def minWidth (σ : ℝ → ℝ) (n m : ℕ) : ℕ∞ :=
  ⨅ (w : ℕ) (_ : IsUniversalWidth σ n m w), (w : ℕ∞)

/-- The Radon-Hurwitz number: `ρ((2a+1) 2^(4b+c)) = 8b + 2^c` for `0 ≤ c ≤ 3`.
Only positive arguments are meaningful. -/
def radonHurwitz (q : ℕ) : ℕ :=
  8 * (padicValNat 2 q / 4) + 2 ^ (padicValNat 2 q % 4)

/-- `R(n) = max {ρ(n), ρ(n+1)}`. -/
def R (n : ℕ) : ℕ := max (radonHurwitz n) (radonHurwitz (n + 1))

/-- `ReLU(t) = max {t, 0}`. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- Leaky ReLU, `σ_a(t) = max {t, a t}`. -/
noncomputable def leakyRelu (a t : ℝ) : ℝ := max t (a * t)

/-- **Theorem 1.1, lower bound**, for every continuous monotone activation
(nondecreasing or nonincreasing). -/
theorem minWidth_lower_bound (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (σ : ℝ → ℝ) (hσ : Continuous σ) (hmono : Monotone σ ∨ Antitone σ) :
    ((n + min m (R n) : ℕ) : ℕ∞) ≤ minWidth σ n m := by
  sorry

/-- **Theorem 1.1, equality for ReLU.** -/
theorem minWidth_relu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n) :
    minWidth relu n m = ((n + m : ℕ) : ℕ∞) := by
  sorry

/-- **Theorem 1.1, equality for leaky ReLU** with any slope `0 < a < 1`. -/
theorem minWidth_leakyRelu (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hR : m ≤ R n)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    minWidth (leakyRelu a) n m = ((n + m : ℕ) : ℕ∞) := by
  sorry

end MinWidthReLU
