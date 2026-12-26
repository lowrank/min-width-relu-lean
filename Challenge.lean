module

public import MinWidthReLU.PeriodicData
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Minimal width for uniform approximation by ReLU networks

Statement of Theorem 1.1 of Y. Zhong and J. Zhou, *Minimal width for uniform
approximation by ReLU networks via antipodal coincidences*, and the independently
specified threshold bounds from *The first output dimension that saves a ReLU neuron*.
-/

namespace MinWidthReLU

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

/-! ## The first width saving -/

/-- First positive output dimension where the ReLU width is strictly below
the input dimension plus the output dimension. The empty infimum is infinity. -/
noncomputable def firstSaving (d : ℕ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : 0 < r ∧ minWidth relu d r < ((d + r : ℕ) : ℕ∞)), (r : ℕ∞)

/-- Uniform approximation of one prescribed state on one compact set. -/
def NetworkApproxOn {d q : ℕ} (w : ℕ) (K : Set (E d)) (f : E d → E q) : Prop :=
  ∀ ε > 0, ∃ F : E d → E q, IsNetwork relu w F ∧ ∀ x ∈ K, ‖F x - f x‖ < ε

theorem dyadic_le_firstSaving {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ firstSaving (2 ^ k) ∧
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ firstSaving (2 ^ k - 1) := by
  sorry

theorem ambientProjectionDensity_of_universal {w d r : ℕ} (hd : d ≤ w) (hr : r ≤ w)
    (hu : IsUniversalWidth relu d r w) : AmbientProjectionDensity d r w := by
  sorry

theorem uniform_full_width_of_periodic (topology : PeriodicObstructions)
    {d s r : ℕ} (hs : 1 ≤ s) (hd : 64 * 3^s ≤ d) (hr : 1 ≤ r) (hR : r ≤ 2*s+2) :
    minWidth relu d r = ((d+r : ℕ) : ℕ∞) := by
  sorry

theorem logarithmic_le_firstSaving (topology : PeriodicObstructions)
    {d : ℕ} (hd : 192 ≤ d) :
    ((2 * Nat.log 3 (d / 64) + 3 : ℕ) : ℕ∞) ≤ firstSaving d := by
  sorry

theorem firstSaving_log_liminf (topology : PeriodicObstructions) :
    ENNReal.ofReal (2 / Real.logb 2 3) ≤
      Filter.liminf (fun d : ℕ => ENNReal.ofReal ((firstSaving d).toNat / Real.logb 2 d))
        Filter.atTop := by
  sorry

theorem minWidth_general_position (d r : ℕ) :
    minWidth relu d r ≤ ((max (2*d+1) r + 1 : ℕ) : ℕ∞) := by
  sorry

theorem firstSaving_le_add_three {d : ℕ} (hd : 2 ≤ d) :
    firstSaving d ≤ ((d+3 : ℕ) : ℕ∞) := by
  sorry

theorem networkApproxOn_embedding {d q : ℕ} {b : ℝ} (hb : 0 < b)
    {e : E d → E q} (he : ContDiff ℝ 1 e) (hi : Set.InjOn e (Metric.closedBall 0 b))
    (hd : ∀ x ∈ Metric.closedBall 0 b, Function.Injective (fderiv ℝ e x)) :
    NetworkApproxOn (q+1) (Metric.closedBall 0 b) e := by
  sorry

theorem firstSaving_le_add_two_of_projected {d : ℕ} (hd : 2 ≤ d) {hpq : d+1 ≤ 2*d}
    (geom : SmoothProjectedLifts d (d+1) (2*d) hpq) :
    firstSaving d ≤ ((d+2 : ℕ) : ℕ∞) := by
  sorry

theorem above_power_firstSaving {k : ℕ} (hk : 2 ≤ k)
    (geom : ∀ d : ℕ, (d = 5 ∨ 8 ≤ d) →
      ∃ hpq, SmoothProjectedLifts d (d+1) (2*d) hpq) :
    firstSaving (2^k+1) ≤ ((2^k+3 : ℕ) : ℕ∞) := by
  sorry

theorem block_firstSaving (geom : RetractionBlockApproximations)
    {ℓ s d : ℕ} (hs : 1 ≤ s) (hℓ : 3*s ≤ ℓ)
    (hlo : 2^(ℓ+1)-2*s-s ≤ d) (hhi : d ≤ 2^(ℓ+1)-2*s) :
    firstSaving d ≤ ((2^(ℓ+1)-2*s-s+2 : ℕ) : ℕ∞) := by
  sorry

theorem near_power_real_firstSaving (geom : RetractionBlockApproximations)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ b : ℕ, firstSaving (2^k-⌊a*k⌋₊) ≤ b ∧
      (b:ℝ) + min (a/2) (1-a) * k ≤ ((2^k-⌊a*k⌋₊ : ℕ):ℝ) + 6 := by
  sorry

theorem firstSaving_le_iff_saved {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    firstSaving d ≤ r ↔ minWidth relu d r < ((d+r : ℕ) : ℕ∞) := by
  sorry

theorem combined_threshold_lower (topology : PeriodicObstructions) {d : ℕ} (hd : 192 ≤ d) :
    ((max (R d + 1) (2 * Nat.log 3 (d/64) + 3) : ℕ) : ℕ∞) ≤ firstSaving d := by
  sorry

theorem radon_cutoff_one_two {d : ℕ} (h : d % 4 = 1 ∨ d % 4 = 2) : R d = 2 := by
  sorry

end MinWidthReLU
