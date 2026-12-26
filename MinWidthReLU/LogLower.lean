module

public import MinWidthReLU.OutputExtension

@[expose] public section

namespace MinWidthReLU

/-- Common dimension and valuation window for the odd and even homotopy calculations. -/
structure PeriodicIndices (d s i H : ℕ) : Prop where
  valuation : padicValNat 3 i = s
  lower : d ≤ 5*i
  upper : 5*i < d + 10 * 3^s
  half : H + 2*i = (d+1)/2
  large : 2 * 3^s < H
  roomLeft : 2*s + 3 ≤ H
  roomRight : H + 2*s + 2 ≤ i

private theorem linear_le_three_pow (s : ℕ) : 2*s + 1 ≤ 3^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

theorem exists_periodicIndices {d s : ℕ} (_hs : 1 ≤ s) (hd : 64 * 3^s ≤ d) :
    ∃ i H, PeriodicIndices d s i H := by
  let L := 3^s
  have hL : 0 < L := by dsimp [L]; positivity
  have hds : 64*L ≤ d := hd
  let b := (d-1)/(5*L)
  have hdiv := Nat.mod_add_div (d-1) (5*L)
  have hmod := Nat.mod_lt (d-1) (by omega : 0 < 5*L)
  change (d-1) % (5*L) + 5*L*b = d-1 at hdiv
  let j := if 3 ∣ b+1 then b+2 else b+1
  have hj : ¬3 ∣ j := by
    by_cases h : 3 ∣ b+1
    · have e : j = b+2 := by simp [j, h]
      rw [e]
      omega
    · simp [j, h]
  have hjpos : 0 < j := by by_cases h : 3 ∣ b+1 <;> simp [j, h]
  let i := L*j
  have hi : d ≤ 5*i ∧ 5*i < d+10*L := by
    dsimp only [i,j]
    split <;> simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] <;> omega
  have hv : padicValNat 3 i = s := by
    rw [show i = 3^s*j from rfl, padicValNat.mul (by positivity) (by omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hj, add_zero]
  have hsL : 2*s+1 ≤ L := linear_le_three_pow s
  let H := (d+1)/2-2*i
  have hH : H+2*i = (d+1)/2 := by dsimp [H]; omega
  exact ⟨i,H,hv,hi.1,hi.2,hH,by change 2*L < H; omega,by omega,by omega⟩

/-- Iteration of the double suspension on chosen generators, in additive notation. -/
def doubleSuspensions {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
    (T : (j : ℕ) → G j →+ G (j+1)) (x : G 0) : (j : ℕ) → G j
  | 0 => x
  | j+1 => T j (doubleSuspensions T x j)

theorem doubleSuspensions_eq {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]
    (T : (j : ℕ) → G j →+ G (j+1)) (x : (j : ℕ) → G j) {N : ℕ}
    (step : ∀ j < N, T j (x j) = 3 • x (j+1)) {j : ℕ} (hj : j ≤ N) :
    doubleSuspensions T (x 0) j = (3^j : ℕ) • x j := by
  induction j with
  | zero => simp [doubleSuspensions]
  | succ j ih =>
    rw [doubleSuspensions, ih (by omega), map_nsmul, step j (by omega), smul_smul, pow_succ]

/-- An element survives exactly through the penultimate double-suspension level
when the last two chosen generators have the indicated order. -/
theorem gray_tower_endpoints {G : ℕ → Type*} [∀ j, AddCommGroup (G j)] (s : ℕ)
    (T : (j : ℕ) → G j →+ G (j+1)) (x : (j : ℕ) → G j)
    (step : ∀ j < s+1, T j (x j) = 3 • x (j+1))
    (hprev : addOrderOf (x s) = 3^(s+1)) (hlast : addOrderOf (x (s+1)) = 3^(s+1)) :
    doubleSuspensions T (x 0) s ≠ 0 ∧ doubleSuspensions T (x 0) (s+1) = 0 := by
  constructor
  · rw [doubleSuspensions_eq T x step (show s ≤ s+1 by omega)]
    intro hz
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [hprev] at hdiv
    have hpos : 0 < (3:ℕ)^s := by positivity
    exact (Nat.not_dvd_of_pos_of_lt hpos (show 3^s < 3^(s+1) by rw [pow_succ]; omega)) hdiv
  · rw [doubleSuspensions_eq T x step le_rfl, ← addOrderOf_dvd_iff_nsmul_eq_zero, hlast]

/-- A regular-fiber or attaching-map argument supplies a counterexample at the
last output. The network construction propagates it to every smaller output. -/
theorem full_width_below_obstruction {d r R : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrR : r ≤ R)
    (obstruct : ¬ IsUniversalWidth relu d R (d+R-1)) :
    minWidth relu d r = ((d+r : ℕ) : ℕ∞) := by
  have h : ¬ IsUniversalWidth relu d r (d+r-1) := by
    intro hsmall
    apply obstruct
    clear obstruct
    induction R, hrR using Nat.le_induction with
    | base => exact hsmall
    | succ t ht ih =>
      have step := ih.add_output hd (show d ≤ d+t-1 by omega)
      rwa [show d+t-1+1 = d+(t+1)-1 by omega] at step
  have hge := minWidth_ge_of_nonuniversal h
  rw [show d+r-1+1 = d+r by omega] at hge
  exact le_antisymm (minWidth_le (isUniversalWidth_relu hd)) hge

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
  framed : IsUniversalWidth relu d (2*s+2) (d+(2*s+2)-1) →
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
  attaching : IsUniversalWidth relu d (2*s+2) (d+(2*s+2)-1) →
    doubleSuspensions susp (x 0) (s+1) = 0 → single (doubleSuspensions susp (x 0) s) = 0

attribute [instance] OddSuspensionData.group EvenSuspensionData.group EvenSuspensionData.targetGroup

theorem OddSuspensionData.obstruct {d s : ℕ} (D : OddSuspensionData d s) :
    ¬ IsUniversalWidth relu d (2*s+2) (d+(2*s+2)-1) := by
  intro h
  obtain ⟨y, hy⟩ := D.framed h
  rw [D.exponent, doubleSuspensions_eq _ _ D.step le_rfl] at hy
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy
  rw [D.order] at hdiv
  have hp : 0 < (3:ℕ)^s := by positivity
  exact (Nat.not_dvd_of_pos_of_lt hp (show 3^s < 3^(s+1) by rw [pow_succ]; omega)) hdiv

theorem EvenSuspensionData.obstruct {d s : ℕ} (D : EvenSuspensionData d s) :
    ¬ IsUniversalWidth relu d (2*s+2) (d+(2*s+2)-1) := by
  intro h
  obtain ⟨hn, hz⟩ := gray_tower_endpoints s D.susp D.x D.step D.prevOrder D.lastOrder
  exact hn (D.injective ((D.attaching h hz).trans D.single.map_zero.symm))

/-- Geometric hypotheses still to be constructed in Lean, only in the
two parity-specific index ranges where they are used. -/
structure PeriodicObstructions : Prop where
  odd : ∀ s i H, 1 ≤ s → padicValNat 3 i = s → s+1 ≤ H → H+2*s+2 ≤ i →
    Nonempty (OddSuspensionData (2*H-1+4*i) s)
  even : ∀ s i H, 1 ≤ s → padicValNat 3 i = s → 2*s+3 ≤ H → H+s+2 ≤ i →
    Nonempty (EvenSuspensionData (2*H+4*i) s)

theorem uniform_full_width_of_periodic (topology : PeriodicObstructions)
    {d s r : ℕ} (hs : 1 ≤ s) (hd : 64 * 3^s ≤ d) (hr : 1 ≤ r) (hR : r ≤ 2*s+2) :
    minWidth relu d r = ((d+r : ℕ) : ℕ∞) := by
  obtain ⟨i,H,h⟩ := exists_periodicIndices hs hd
  have hhalf := h.half
  have hleft := h.roomLeft
  have hright := h.roomRight
  have hpow : 0 < 3^s := by positivity
  apply full_width_below_obstruction (by omega) hr hR
  by_cases even : d % 2 = 0
  · rw [show d = 2*H+4*i by omega]
    obtain ⟨D⟩ := topology.even s i H hs h.valuation hleft (by omega)
    exact D.obstruct
  · rw [show d = 2*H-1+4*i by omega]
    obtain ⟨D⟩ := topology.odd s i H hs h.valuation (by omega) hright
    exact D.obstruct

theorem logarithmic_le_firstSaving (topology : PeriodicObstructions)
    {d : ℕ} (hd : 192 ≤ d) :
    ((2 * Nat.log 3 (d / 64) + 3 : ℕ) : ℕ∞) ≤ firstSaving d := by
  have h3 : 3 ≤ d/64 := by omega
  have hs := Nat.log_pos (by decide : 1 < 3) h3
  have hpow := Nat.pow_log_le_self 3 (show d/64 ≠ 0 by omega)
  exact le_firstSaving_iff.mpr fun r hr hlt =>
    (uniform_full_width_of_periodic topology hs (by omega) hr (by omega)).ge

/-- The explicit additive-constant estimate behind the asymptotic slope. -/
theorem real_log_le_firstSaving_bound {d : ℕ} (hd : 192 ≤ d) :
    2 * Real.logb 3 (d : ℝ) ≤ (2 * Nat.log 3 (d/64) + 3 : ℕ) + 2 * Real.logb 3 64 := by
  let s := Nat.log 3 (d/64)
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (d/64)
  have h : d < 64 * 3^(s+1) := by change d/64 < 3^(s+1) at hn; omega
  have h' : (d:ℝ) < 64 * (3:ℝ)^(s+1) := by exact_mod_cast h
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl := Real.logb_lt_logb (by norm_num : (1:ℝ) < 3) hd' h'
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at hl
  norm_num at hl
  change 2 * Real.logb 3 (d:ℝ) ≤ ((2*s+3 : ℕ):ℝ) + 2 * Real.logb 3 64
  push_cast
  linarith

/-- The liminf lower bound in eventual form. Every finite upper bound on the
first saving satisfies the stated ratio, so the conclusion also covers dimensions
where no finite saving has been supplied to Lean. -/
theorem logarithmic_slope (topology : PeriodicObstructions) {c : ℝ}
    (hc : c < 2 / Real.logb 2 3) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ r : ℕ, firstSaving d ≤ r → c ≤ (r:ℝ) / Real.logb 2 d := by
  have hg : Filter.Tendsto (fun d : ℕ => Real.logb 2 d) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  let A := 2 / Real.logb 2 3
  have hpos : 0 < A-c := sub_pos.mpr hc
  filter_upwards [Filter.eventually_ge_atTop 192,
    hg.eventually_ge_atTop (2 * Real.logb 3 64 / (A-c))] with d hd hbig
  intro r hr
  have hbound := ENat.natCast_le_natCast.mp ((logarithmic_le_firstSaving topology hd).trans hr)
  have hr' : ((2 * Nat.log 3 (d/64) + 3 : ℕ) : ℝ) ≤ r := by exact_mod_cast hbound
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.logb 2 d := Real.logb_pos (by norm_num) hd'
  have hbase : A * Real.logb 2 d = 2 * Real.logb 3 d := by
    unfold A Real.logb
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)),
      ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<3))]
  have hdiff := (div_le_iff₀ hpos).mp hbig
  apply (le_div_iff₀ hlog).mpr
  nlinarith [real_log_le_firstSaving_bound hd]


end MinWidthReLU
