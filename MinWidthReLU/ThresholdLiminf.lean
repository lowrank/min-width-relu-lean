module

public import MinWidthReLU.GeneralPositionUpper
public import MinWidthReLU.LogLower

@[expose] public section

namespace MinWidthReLU

/-- The actual liminf, taken in the extended nonnegative reals so an infinite
liminf is allowed. For d ≥ 2 the threshold is finite by the general-position bound. -/
theorem firstSaving_log_liminf (topology : PeriodicObstructions) :
    ENNReal.ofReal (2 / Real.logb 2 3) ≤
      Filter.liminf (fun d : ℕ => ENNReal.ofReal ((firstSaving d).toNat / Real.logb 2 d))
        Filter.atTop := by
  apply (Filter.le_liminf_iff').mpr
  intro c hc
  have hp : 0 < 2 / Real.logb 2 3 :=
    div_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hcfin := (hc.trans ENNReal.ofReal_lt_top).ne
  have hreal : c.toReal < 2 / Real.logb 2 3 := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      (ENNReal.toReal_lt_toReal hcfin ENNReal.ofReal_ne_top).mpr hc
  filter_upwards [logarithmic_slope topology hreal, Filter.eventually_ge_atTop 2] with d h hd
  have hfin := ((firstSaving_le_add_three hd).trans_lt (ENat.natCast_lt_top _)).ne
  rw [← ENNReal.ofReal_toReal hcfin]
  exact ENNReal.ofReal_le_ofReal (h _ (ENat.natCast_toNat hfin).ge)

end MinWidthReLU
