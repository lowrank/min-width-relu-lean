module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-! Fixed definitions for the geometric input to the Palomar statements. -/

namespace MinWidthReLU

open Set Metric

/-- `ℝ^n` with the Euclidean norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The first `k` coordinates. -/
def proj {k w : ℕ} (h : k ≤ w) : E w →ₗ[ℝ] E k where
  toFun x := WithLp.toLp 2 fun i => x (Fin.castLE h i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Extension by zero. -/
def pad (k w : ℕ) : E k →ₗ[ℝ] E w where
  toFun x := WithLp.toLp 2 fun i => if h : (i : ℕ) < k then x ⟨i, h⟩ else 0
  map_add' x y := by ext i; by_cases h : (i : ℕ) < k <;> simp [h]
  map_smul' c x := by ext i; by_cases h : (i : ℕ) < k <;> simp [h]

/-- A smooth global change of ambient coordinates, specified by the
finite-dimensional inverse function theorem's hypotheses. -/
def RegularChange {w : ℕ} (H : E w → E w) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) H ∧ Function.Bijective H ∧
  ∀ x, Function.Injective (fderiv ℝ H x)

/-- Ambient projection density is a geometric property, expressed without networks. -/
def AmbientProjectionDensity (d r w : ℕ) : Prop :=
  ∀ K : Set (E d), IsCompact K → ∀ f : E d → E r, ContinuousOn f K →
    ∀ ε > 0, ∃ H : E w → E w, RegularChange H ∧
      ∀ x ∈ K, ‖pad w r (H (pad d w x)) - f x‖ < ε

/-- The geometry alone: first-coordinate projections of C¹ embeddings of
balls approximate all continuous targets. Each embedding is specified by
injectivity and injectivity of its derivative on the ball. -/
def SmoothProjectedLifts (d p q : ℕ) (hpq : p ≤ q) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ f : E d → E p, Continuous f → ∀ ε > 0,
    ∃ e : E d → E q, ContDiff ℝ 1 e ∧ InjOn e (closedBall 0 b) ∧
      (∀ x ∈ closedBall 0 b, Function.Injective (fderiv ℝ e x)) ∧
      ∀ x ∈ closedBall 0 b, ‖proj hpq (e x) - f x‖ < ε

/-- The projected approximations in the retraction theorem, on precisely the
dimension blocks used in the estimate below powers of two. -/
def RetractionBlockApproximations : Prop :=
  ∀ (ℓ s d : ℕ), 1 ≤ s → 3*s ≤ ℓ →
    let N := 2^(ℓ+1)-2*s
    N-s ≤ d → d ≤ N → ∃ hpq, SmoothProjectedLifts d (N-s+1) (d+N-s) hpq

end MinWidthReLU
