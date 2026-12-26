module

public import MinWidthReLU.WidthBounds
public import MinWidthReLU.EmbeddedApproximation

@[expose] public section

namespace MinWidthReLU

/-- The projected approximations in the retraction theorem, on precisely the
dimension blocks used in the estimate below powers of two. -/
def RetractionBlockApproximations : Prop :=
  ∀ (ℓ s d : ℕ), 1 ≤ s → 3*s ≤ ℓ →
    let N := 2^(ℓ+1)-2*s
    N-s ≤ d → d ≤ N → ∃ hpq, SmoothProjectedLifts d (N-s+1) (d+N-s) hpq

/-- Apply the retraction input at any dimension of the full block. -/
theorem block_firstSaving (geom : RetractionBlockApproximations)
    {ℓ s d : ℕ} (hs : 1 ≤ s) (hℓ : 3*s ≤ ℓ)
    (hlo : 2^(ℓ+1)-2*s-s ≤ d) (hhi : d ≤ 2^(ℓ+1)-2*s) :
    firstSaving d ≤ ((2^(ℓ+1)-2*s-s+2 : ℕ) : ℕ∞) := by
  obtain ⟨hpq,h⟩ := geom ℓ s d hs hℓ hlo hhi
  have hN := Nat.lt_two_pow_self (n := ℓ+1)
  exact interval_firstSaving (by omega) hpq h.projected

/-- At output d+2 the projected approximation at d+1 outputs saves one neuron. -/
theorem firstSaving_le_add_two_of_projected {d : ℕ} (hd : 2 ≤ d) {hpq : d+1 ≤ 2*d}
    (geom : SmoothProjectedLifts d (d+1) (2*d) hpq) :
    firstSaving d ≤ ((d+2 : ℕ) : ℕ∞) :=
  firstSaving_le_of_projected (by omega) (by omega) geom.projected

/-- Apply the exceptional-dimension theorem for projected approximations to 2^k+1. -/
theorem above_power_firstSaving {k : ℕ} (hk : 2 ≤ k)
    (geom : ∀ d : ℕ, (d = 5 ∨ 8 ≤ d) →
      ∃ hpq, SmoothProjectedLifts d (d+1) (2*d) hpq) :
    firstSaving (2^k+1) ≤ ((2^k+3 : ℕ) : ℕ∞) := by
  have hdim : 2^k+1 = 5 ∨ 8 ≤ 2^k+1 := by
    rcases eq_or_lt_of_le hk with rfl | hk'
    · decide
    · right
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega)
      omega
  obtain ⟨_,h⟩ := geom _ hdim
  exact firstSaving_le_add_two_of_projected (by omega) h

/-- The logarithmic saving at d = 2^k - floor(a k), with the rounding loss
bounded by six outputs, conditional on the retraction theorem's geometry. -/
theorem near_power_real_firstSaving (geom : RetractionBlockApproximations)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ b : ℕ, firstSaving (2^k-⌊a*k⌋₊) ≤ b ∧
      (b:ℝ) + min (a/2) (1-a) * k ≤ ((2^k-⌊a*k⌋₊ : ℕ):ℝ) + 6 := by
  obtain ⟨K,hK⟩ := exists_nat_ge (max (4/a) (4/(1-a)))
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := (div_le_iff₀ ha).mp ((le_max_left _ _).trans (hK.trans hKk))
  have h₂ := (div_le_iff₀ (sub_pos.mpr ha')).mp ((le_max_right _ _).trans (hK.trans hKk))
  let t := ⌊a*k⌋₊
  have ht₁ : (t:ℝ) ≤ a*k := Nat.floor_le (by positivity)
  have ht₂ : a*k < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : 3 ≤ t := by exact_mod_cast (show (3:ℝ) ≤ t from by linarith)
  have htk : t+3 ≤ k := by exact_mod_cast (show (t:ℝ)+3 ≤ k from by linarith)
  obtain ⟨b,hb,hs⟩ := near_power_firstSaving ht htk (fun s N d hs hsk hN hd₁ hd₂ => by
    have hk' : k-1+1 = k := by omega
    subst N
    have h := geom (k-1) s d hs hsk
    dsimp only at h
    rw [hk'] at h
    obtain ⟨hpq,lifts⟩ := h hd₁ hd₂
    exact ⟨hpq,lifts.projected⟩)
  refine ⟨b,hb,?_⟩
  have hlift : (min (t:ℝ) (2*((k:ℝ)-t))) - 10 ≤ 2*((2:ℝ)^k-t-b) := by exact_mod_cast hs
  have hkt : t ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  change (b:ℝ) + _ ≤ ((2^k-t : ℕ):ℝ) + 6
  rw [Nat.cast_sub hkt]
  push_cast
  have hl := mul_le_mul_of_nonneg_right (min_le_left (a/2) (1-a)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hr := mul_le_mul_of_nonneg_right (min_le_right (a/2) (1-a)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  rcases le_total (t:ℝ) (2*((k:ℝ)-t)) with h | h
  · rw [min_eq_left h] at hlift
    linarith
  · rw [min_eq_right h] at hlift
    linarith

end MinWidthReLU
