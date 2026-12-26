module

public import MinWidthReLU.Threshold

@[expose] public section

namespace MinWidthReLU

/-- The dyadic exponent provided by the Wu class of the double point manifold. -/
def wuExponent (d : ℕ) : ℕ := 2 ^ Nat.log 2 (d+1) - 1

theorem wuExponent_on_block {d j : ℕ} (h₁ : 2^j-1 ≤ d) (h₂ : d ≤ 2*(2^j-1)) :
    wuExponent d = 2^j-1 := by
  have hp : 0 < (2:ℕ)^j := by positivity
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^j ≤ d+1 by omega)
  have hu := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero d)
    (show d+1 < 2^(j+1) by rw [pow_succ]; omega)
  change Nat.log 2 (d+1) < j+1 at hu
  rw [wuExponent, show Nat.log 2 (d+1) = j by omega]

theorem wu_ratio_bounds {d : ℕ} (hd : 1 ≤ d) :
    (1/2 : ℝ) ≤ (wuExponent d : ℝ) / d ∧ (wuExponent d : ℝ) / d ≤ 1 := by
  have hlo := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  change 2 ^ Nat.log 2 (d+1) ≤ d+1 at hlo
  have hup := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d+1)
  rw [pow_succ] at hup
  have hp : 0 < (2:ℕ)^Nat.log 2 (d+1) := by positivity
  have h₁ : d ≤ 2*wuExponent d := by unfold wuExponent; omega
  have h₂ : wuExponent d ≤ d := by unfold wuExponent; omega
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [le_div_iff₀ hd', div_le_iff₀ hd']
  constructor
  · have h' : (d:ℝ) ≤ 2*(wuExponent d:ℝ) := by exact_mod_cast h₁
    linarith
  · simpa using (show (wuExponent d:ℝ) ≤ d by exact_mod_cast h₂)

private theorem approximate_on_block {b : ℕ} (hb : 0 < b) {t : ℝ}
    (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    ∃ d : ℕ, b ≤ d ∧ d ≤ 2*b ∧ |(b:ℝ)/d-t| ≤ 1/(b:ℝ) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ht : 0 < t := by linarith
  let d := ⌊(b:ℝ)/t⌋₊
  have hbt : (b:ℝ) ≤ (b:ℝ)/t := (le_div_iff₀ ht).mpr (by nlinarith)
  have hbd : b ≤ d := Nat.le_floor hbt
  have hd' : (0:ℝ) < d := by exact_mod_cast (hb.trans_le hbd)
  have flo : (d:ℝ) ≤ (b:ℝ)/t := Nat.floor_le (by positivity)
  have ceil : (b:ℝ)/t < d+1 := Nat.lt_floor_add_one _
  have hub : (d:ℝ) ≤ 2*b := by
    apply flo.trans
    apply (div_le_iff₀ ht).mpr
    nlinarith
  refine ⟨d,hbd,by exact_mod_cast hub,?_⟩
  have h₁ := (le_div_iff₀ ht).mp flo
  have h₂ := (div_lt_iff₀ ht).mp ceil
  have low : t ≤ (b:ℝ)/d := (le_div_iff₀ hd').mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr low)]
  calc
    (b:ℝ)/d-t ≤ 1/d := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd', add_mul, div_mul_cancel₀ _ hd'.ne']
      nlinarith
    _ ≤ 1/(b:ℝ) := one_div_le_one_div_of_le hb' (by exact_mod_cast hbd)

/-- Exact cluster interval of the explicit exponent ratio. This is an arithmetic
statement about the Wu calculation and makes no assumption about width thresholds. -/
theorem wu_ratio_cluster_iff (t : ℝ) :
    (∀ ε > 0, ∀ N : ℕ, ∃ d ≥ N, |(wuExponent d : ℝ)/d-t| < ε) ↔
      1/2 ≤ t ∧ t ≤ 1 := by
  constructor
  · intro h
    constructor
    · by_contra! ht
      obtain ⟨d, hd, he⟩ := h ((1/2-t)/2) (by linarith) 1
      have hl := (wu_ratio_bounds hd).1
      have hu := (abs_lt.mp he).2
      linarith
    · by_contra! ht
      obtain ⟨d, hd, he⟩ := h ((t-1)/2) (by linarith) 1
      have hu := (wu_ratio_bounds hd).2
      have hl := (abs_lt.mp he).1
      linarith
  · rintro ⟨hl,hu⟩ ε hε N
    obtain ⟨a,ha⟩ := exists_nat_gt (1/ε)
    let j := max (N+1) (a+1)
    let b := 2^j-1
    have hp : j < 2^j := Nat.lt_two_pow_self
    have hN : N < b := by dsimp [b,j] at *; omega
    have ha' : a < b := by dsimp [b,j] at *; omega
    have hb : 0 < b := by omega
    obtain ⟨d,hbd,hdb,he⟩ := approximate_on_block hb hl hu
    refine ⟨d,by omega,?_⟩
    rw [wuExponent_on_block (j:=j) hbd hdb]
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hinv : 1/ε < (b:ℝ) := ha.trans (by exact_mod_cast ha')
    exact he.trans_lt ((div_lt_iff₀ hb').mpr (by linarith [(div_lt_iff₀ hε).mp hinv]))

/-- If matching lower and upper estimates hold along a sequence of even input
dimensions, the finite threshold divided by the dimension tends to one half. -/
theorem half_ratio_of_bounds (d : ℕ → ℕ) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (bounds : ∀ᶠ j in Filter.atTop,
      Even (d j) ∧ ((d j/2 : ℕ) : ℕ∞) ≤ firstSaving (d j) ∧
        firstSaving (d j) ≤ ((d j/2+4 : ℕ) : ℕ∞)) :
    Filter.Tendsto (fun j => ((firstSaving (d j)).toNat : ℝ) / d j) Filter.atTop (nhds (1/2)) := by
  have hzero := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).comp hd
  have hup : Filter.Tendsto (fun j => (1/2 : ℝ) + 4/d j) Filter.atTop (nhds (1/2)) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1/2:ℝ))).add hzero
  have hboth : ∀ᶠ j in Filter.atTop,
      (1/2 : ℝ) ≤ ((firstSaving (d j)).toNat : ℝ)/d j ∧
      ((firstSaving (d j)).toNat : ℝ)/d j ≤ 1/2 + 4/d j := by
    filter_upwards [bounds, hd.eventually_ge_atTop 1] with j hj hjpos
    rcases hj with ⟨⟨n,hn⟩,hl,hu⟩
    have hfin : firstSaving (d j) ≠ ⊤ := (hu.trans_lt (ENat.natCast_lt_top _)).ne
    rw [← ENat.natCast_toNat hfin, ENat.natCast_le_natCast] at hl hu
    have hhalf : d j/2 = n := by omega
    rw [hhalf] at hl hu
    have hn' : (d j:ℝ) = n+n := by exact_mod_cast hn
    have hp : (0:ℝ) < d j := by exact_mod_cast (show 0 < d j by omega)
    have hl' : (n:ℝ) ≤ (firstSaving (d j)).toNat := by exact_mod_cast hl
    have hu' : ((firstSaving (d j)).toNat:ℝ) ≤ n+4 := by exact_mod_cast hu
    rw [le_div_iff₀ hp, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)


end MinWidthReLU
