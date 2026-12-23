module

public import Mathlib
public import MinWidthReLU.UpperRelu

@[expose] public section

/-!
# The upper bound for leaky ReLU

Iterating `σ_a` gives `σ_(a^j)`, which converges to ReLU, so every ReLU network
is approximated on compact sets by leaky ReLU networks of the same width.
-/

namespace MinWidthReLU

variable {n m w : ℕ} {a : ℝ}

theorem continuous_leakyRelu (a : ℝ) : Continuous (leakyRelu a) := by
  unfold leakyRelu; fun_prop

theorem leakyRelu_leakyRelu {b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (t : ℝ) : leakyRelu a (leakyRelu b t) = leakyRelu (b * a) t := by
  unfold leakyRelu
  rcases le_total 0 t with ht | ht
  · have hab : b * a < 1 := by nlinarith
    rw [max_eq_left (a := t) (b := b * t) (by nlinarith), max_eq_left (by nlinarith),
      max_eq_left (by nlinarith)]
  · have h1 : t ≤ b * t := by nlinarith
    have h2 : b * t ≤ 0 := by nlinarith
    have h3 : b * t ≤ a * (b * t) := by nlinarith
    rw [max_eq_right h1, max_eq_right h3, max_eq_right (by nlinarith)]
    ring

theorem abs_leakyRelu_sub_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (t : ℝ) :
    |leakyRelu b t - relu t| ≤ b * |t| := by
  unfold leakyRelu relu
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left (a := t) (b := b * t) (by nlinarith), max_eq_left ht, sub_self, abs_zero]
    positivity
  · rw [max_eq_right (a := t) (b := b * t) (by nlinarith), max_eq_right ht, sub_zero, abs_mul,
      abs_of_pos hb]

theorem norm_le_norm_of_coord {k : ℕ} {u v : E k} (h : ∀ i, |u i| ≤ |v i|) : ‖u‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem norm_coordwise_relu_sub_le {k : ℕ} (u v : E k) :
    ‖coordwise relu u - coordwise relu v‖ ≤ ‖u - v‖ :=
  norm_le_norm_of_coord fun i => abs_max_sub_max_le_abs (u i) (v i) 0

theorem norm_coordwise_leaky_sub_le {k : ℕ} {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (v : E k) :
    ‖coordwise (leakyRelu b) v - coordwise relu v‖ ≤ b * ‖v‖ := by
  have : b * ‖v‖ = ‖b • v‖ := by rw [norm_smul, Real.norm_of_nonneg hb.le]
  rw [this]
  refine norm_le_norm_of_coord fun i => ?_
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hb]
  exact abs_leakyRelu_sub_le hb hb1 (v i)

/-- Extra identity layers turn slope `a` into slope `a^(j+1)`. -/
theorem IsHidden.iterate_leaky (ha : 0 < a) (ha1 : a < 1) {k : ℕ} (hk : k ≤ w) {g : E n → E k}
    (h : IsHidden (leakyRelu a) w n k fun x => coordwise (leakyRelu a) (g x)) (j : ℕ) :
    IsHidden (leakyRelu a) w n k fun x => coordwise (leakyRelu (a ^ (j + 1))) (g x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h1 := IsHidden.next ih hk (AffineMap.id ℝ (E k))
    have e : (fun x => coordwise (leakyRelu a) (AffineMap.id ℝ (E k)
        (coordwise (leakyRelu (a ^ (j + 1))) (g x)))) =
        fun x => coordwise (leakyRelu (a ^ (j + 1 + 1))) (g x) := by
      funext x; ext i
      change leakyRelu a (leakyRelu (a ^ (j + 1)) (g x i)) = leakyRelu (a ^ (j + 1 + 1)) (g x i)
      rw [leakyRelu_leakyRelu ha ha1 (pow_pos ha _) (pow_lt_one₀ ha.le ha1 (Nat.succ_ne_zero j)),
        ← pow_succ]
    rwa [e] at h1

/-- Replacing one ReLU layer by leaky ReLU layers. -/
theorem exists_leaky_layer (ha : 0 < a) (ha1 : a < 1) {k : ℕ} (hk : k ≤ w) {g : E n → E k}
    (hg : Continuous g)
    (h : IsHidden (leakyRelu a) w n k fun x => coordwise (leakyRelu a) (g x))
    {K : Set (E n)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ G : E n → E k, IsHidden (leakyRelu a) w n k G ∧
      ∀ x ∈ K, ‖G x - coordwise relu (g x)‖ < η := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < η / (|M| + 1) by positivity) ha1
  have hj' : a ^ (j + 1) < η / (|M| + 1) :=
    (pow_le_pow_of_le_one ha.le ha1.le (Nat.le_succ j)).trans_lt hj
  refine ⟨_, h.iterate_leaky ha ha1 hk j, fun x hx => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hj'
  have h1 := (hM x hx).trans (le_abs_self M)
  have h2 : a ^ (j + 1) * ‖g x‖ < η := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (pow_pos ha (j + 1)).le, pow_pos ha (j + 1)]
  exact (norm_coordwise_leaky_sub_le (pow_pos ha (j + 1))
    (pow_lt_one₀ ha.le ha1 (Nat.succ_ne_zero j)) (g x)).trans_lt h2

theorem affine_close {k l : ℕ} (A : E k →ᵃ[ℝ] E l) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x y, ‖x - y‖ < δ → ‖A x - A y‖ < η := by
  set L := LinearMap.toContinuousLinearMap A.linear with hL
  refine ⟨η / (‖L‖ + 1), by positivity, fun x y h => ?_⟩
  have h1 : A x - A y = L (x - y) := by
    have := A.linear_apply_vsub x y
    simpa [hL] using this.symm
  rw [h1]
  rw [lt_div_iff₀ (by positivity)] at h
  have := L.le_opNorm (x - y)
  nlinarith [norm_nonneg (x - y)]

theorem IsHidden.exists_leaky_near (ha : 0 < a) (ha1 : a < 1) {k : ℕ} {g : E n → E k}
    (hg : IsHidden relu w n k g) {K : Set (E n)} (hK : IsCompact K) :
    ∀ η > 0, ∃ G : E n → E k, IsHidden (leakyRelu a) w n k G ∧ ∀ x ∈ K, ‖G x - g x‖ < η := by
  induction hg with
  | first hk A =>
    intro η hη
    exact exists_leaky_layer ha ha1 hk (AffineMap.continuous_of_finiteDimensional A)
      (.first hk A) hK hη
  | @next k₀ l₀ g₀ _ hl A ih =>
    intro η hη
    obtain ⟨δ, hδ, hA⟩ := affine_close A (half_pos hη)
    obtain ⟨G, hG, h1⟩ := ih δ hδ
    obtain ⟨G', hG', h2⟩ := exists_leaky_layer ha ha1 hl
      ((AffineMap.continuous_of_finiteDimensional A).comp (hG.continuous (continuous_leakyRelu a)))
      (.next hG hl A) hK (half_pos hη)
    refine ⟨G', hG', fun x hx => ?_⟩
    have h3 := norm_sub_le_norm_sub_add_norm_sub (G' x) (coordwise relu (A (G x)))
      (coordwise relu (A (g₀ x)))
    refine h3.trans_lt ?_
    have h4 := (norm_coordwise_relu_sub_le _ _).trans_lt (hA _ _ (h1 x hx))
    have h5 := h2 x hx
    simp only [Function.comp_apply] at h5
    linarith

/-- Leaky ReLU networks of width `n + m` are universal. -/
theorem isUniversalWidth_leakyRelu (ha : 0 < a) (ha1 : a < 1) (hn : 1 ≤ n) :
    IsUniversalWidth (leakyRelu a) n m (n + m) := by
  intro K hK f hf ε hε
  obtain ⟨F, ⟨k, g, A, hg, rfl⟩, h1⟩ := isUniversalWidth_relu hn K hK f hf (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hA⟩ := affine_close A (half_pos hε)
  obtain ⟨G, hG, h2⟩ := hg.exists_leaky_near ha ha1 hK δ hδ
  refine ⟨fun x => A (G x), ⟨k, G, A, hG, rfl⟩, fun x hx => ?_⟩
  have h3 := norm_sub_le_norm_sub_add_norm_sub (A (G x)) (A (g x)) (f x)
  have h4 := hA _ _ (h2 x hx)
  have h5 := h1 x hx
  exact h3.trans_lt (by linarith)

end MinWidthReLU
