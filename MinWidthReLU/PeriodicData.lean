module

public import MinWidthReLU.ProjectionGeometry
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-! The sphere-homotopy and geometric hypotheses for the uniform lower bound. -/

namespace MinWidthReLU

/-- Iteration of the double suspension on chosen generators, in additive notation. -/
def doubleSuspensions {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
    (T : (j : ℕ) → G j →+ G (j+1)) (x : G 0) : (j : ℕ) → G j
  | 0 => x
  | j+1 => T j (doubleSuspensions T x j)

/-- Data supplied in odd input dimension by the periodic sphere computation and
the framed-fiber obstruction. The last condition is the divisibility forced
by a projection, after cancelling an odd-to-even suspension at the prime three. -/
structure OddSuspensionData (d s : ℕ) where
  G : ℕ → Type
  [group : ∀ j, AddCommGroup (G j)]
  susp : (j : ℕ) → G j →+ G (j+1)
  x : (j : ℕ) → G j
  step : ∀ j < s, susp j (x j) = 3 • x (j+1)
  order : addOrderOf (x s) = 3^(s+1)
  exponent : ∀ y : G s, (3^(s+1) : ℕ) • y = 0
  framed : AmbientProjectionDensity d (2*s+2) (d+(2*s+2)-1) →
    ∃ y : G s, doubleSuspensions susp (x 0) s = (3^(s+1) : ℕ) • y

/-- Data supplied in even input dimension by Gray's ordinary homotopy classes,
Serre's injective single suspension, and the degree obstruction for the cofiber. -/
structure EvenSuspensionData (d s : ℕ) where
  G : ℕ → Type
  [group : ∀ j, AddCommGroup (G j)]
  H : Type
  [targetGroup : AddCommGroup H]
  susp : (j : ℕ) → G j →+ G (j+1)
  x : (j : ℕ) → G j
  step : ∀ j < s+1, susp j (x j) = 3 • x (j+1)
  prevOrder : addOrderOf (x s) = 3^(s+1)
  lastOrder : addOrderOf (x (s+1)) = 3^(s+1)
  single : G s →+ H
  injective : Function.Injective single
  attaching : AmbientProjectionDensity d (2*s+2) (d+(2*s+2)-1) →
    doubleSuspensions susp (x 0) (s+1) = 0 → single (doubleSuspensions susp (x 0) s) = 0

attribute [instance] OddSuspensionData.group EvenSuspensionData.group EvenSuspensionData.targetGroup

/-- Geometric hypotheses still to be constructed in Lean, only in the
two parity-specific index ranges where they are used. -/
structure PeriodicObstructions : Prop where
  odd : ∀ s i H, 1 ≤ s → padicValNat 3 i = s → s+1 ≤ H → H+2*s+2 ≤ i →
    Nonempty (OddSuspensionData (2*H-1+4*i) s)
  even : ∀ s i H, 1 ≤ s → padicValNat 3 i = s → 2*s+3 ≤ H → H+s+2 ≤ i →
    Nonempty (EvenSuspensionData (2*H+4*i) s)

end MinWidthReLU
