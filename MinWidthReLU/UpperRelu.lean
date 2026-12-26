module

public import Mathlib
public import MinWidthReLU.Lift

@[expose] public section

/-!
# The upper bound for ReLU

Networks of width `n + m` carry the input in `n` neurons and update `m` running
outputs by maxima and minima with affine functions. Clamping at the points of a
finite net, in order of increasing norm, approximates any continuous function.
-/

namespace MinWidthReLU

open Metric RealInnerProductSpace

variable {n m : ℕ}

/-- An affine map given by its coordinates. -/
noncomputable def affOf {a b : ℕ} (L : Fin b → (E a →ᵃ[ℝ] ℝ)) : E a →ᵃ[ℝ] E b :=
  (WithLp.linearEquiv 2 ℝ (Fin b → ℝ)).symm.toLinearMap.toAffineMap.comp (AffineMap.pi L)

theorem affOf_apply {a b : ℕ} (L : Fin b → (E a →ᵃ[ℝ] ℝ)) (x : E a) (i : Fin b) :
    affOf L x i = L i x := rfl

/-- A coordinate as an affine function. -/
noncomputable def coordA {a : ℕ} (i : Fin a) : E a →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj i : E a →L[ℝ] ℝ).toLinearMap.toAffineMap

theorem coordA_apply {a : ℕ} (i : Fin a) (x : E a) : coordA i x = x i := rfl

theorem abs_coord_le {k : ℕ} (v : E k) (i : Fin k) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

theorem continuous_relu : Continuous relu := by unfold relu; fun_prop

theorem IsHidden.continuous {σ : ℝ → ℝ} (hσ : Continuous σ) {w k : ℕ} {g : E n → E k}
    (hg : IsHidden σ w n k g) : Continuous g := by
  induction hg with
  | first _ A =>
    exact (continuous_coordwise hσ _).comp (AffineMap.continuous_of_finiteDimensional A)
  | next _ _ A ih =>
    exact (continuous_coordwise hσ _).comp
      ((AffineMap.continuous_of_finiteDimensional A).comp ih)

/-- Some hidden layer of width `n + m` determines both `x` and `Y x` affinely on `K`. -/
def Carries (K : Set (E n)) (Y : E n → E m) : Prop :=
  ∃ g : E n → E (n + m), IsHidden relu (n + m) n (n + m) g ∧
    ∃ (A : E (n + m) →ᵃ[ℝ] E n) (A' : E (n + m) →ᵃ[ℝ] E m), ∀ x ∈ K, A (g x) = x ∧ A' (g x) = Y x

theorem relu_of_nonneg {t : ℝ} (h : 0 ≤ t) : relu t = t := max_eq_left h

theorem exists_coord_bound {K : Set (E n)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ i, 0 ≤ x i + C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x : E n => x) continuousOn_id
  exact ⟨C, fun x hx i => by
    have := (abs_le.mp ((abs_coord_le x i).trans (hC x hx))).1; linarith⟩

theorem carries_const {K : Set (E n)} (hK : IsCompact K) (c : E m) : Carries K fun _ => c := by
  obtain ⟨C, hC⟩ := exists_coord_bound hK
  let T : E n →ᵃ[ℝ] E (n + m) := affOf fun i => Fin.addCases
    (fun i => coordA i + AffineMap.const ℝ _ C) (fun _ => 0) i
  refine ⟨_, .first le_rfl T, affOf fun i => coordA (Fin.castAdd m i) - AffineMap.const ℝ _ C,
    AffineMap.const ℝ _ c, fun x hx => ⟨?_, rfl⟩⟩
  ext i
  rw [affOf_apply]
  change relu (T x (Fin.castAdd m i)) - C = x i
  have : T x (Fin.castAdd m i) = x i + C := by
    simp only [T, affOf_apply, Fin.addCases_left]; rfl
  rw [this, relu_of_nonneg (hC x hx i)]; ring

/-- One layer replaces every output `Y_j` by `ℓ_j + s relu(s (Y_j - ℓ_j))`. -/
theorem Carries.step {K : Set (E n)} (hK : IsCompact K) {Y : E n → E m} (h : Carries K Y)
    (l : E n →ᵃ[ℝ] E m) (s : ℝ) :
    Carries K fun x => WithLp.toLp 2 fun j => l x j + s * relu (s * (Y x j - l x j)) := by
  obtain ⟨C, hC⟩ := exists_coord_bound hK
  obtain ⟨g, hg, A, A', hA⟩ := h
  let T : E (n + m) →ᵃ[ℝ] E (n + m) := affOf fun i => Fin.addCases
    (fun i => (coordA i).comp A + AffineMap.const ℝ _ C)
    (fun j => s • ((coordA j).comp A' - (coordA j).comp (l.comp A))) i
  let B : E (n + m) →ᵃ[ℝ] E n :=
    affOf fun i => coordA (Fin.castAdd m i) - AffineMap.const ℝ _ C
  let B' : E (n + m) →ᵃ[ℝ] E m :=
    affOf fun j => (coordA j).comp (l.comp B) + s • coordA (Fin.natAdd n j)
  refine ⟨_, .next hg le_rfl T, B, B', fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hA x hx
  have e1 : B (coordwise relu (T (g x))) = x := by
    ext i
    change relu (T (g x) (Fin.castAdd m i)) - C = x i
    have : T (g x) (Fin.castAdd m i) = x i + C := by
      simp only [T, affOf_apply, Fin.addCases_left]
      change A (g x) i + C = _
      rw [h1]
    rw [this, relu_of_nonneg (hC x hx i)]; ring
  refine ⟨e1, ?_⟩
  ext j
  change l (B (coordwise relu (T (g x)))) j + s * relu (T (g x) (Fin.natAdd n j)) = _
  have : T (g x) (Fin.natAdd n j) = s * (Y x j - l x j) := by
    simp only [T, affOf_apply, Fin.addCases_right]
    change s * (A' (g x) j - l (A (g x)) j) = _
    rw [h1, h2]
  rw [e1, this]

theorem Carries.congr {K : Set (E n)} {Y Y' : E n → E m} (h : Carries K Y)
    (e : ∀ x ∈ K, Y x = Y' x) : Carries K Y' := by
  obtain ⟨g, hg, A, A', hA⟩ := h
  exact ⟨g, hg, A, A', fun x hx => ⟨(hA x hx).1, (hA x hx).2.trans (e x hx)⟩⟩

/-- Clamping all outputs between two affine functions. -/
theorem Carries.clamp {K : Set (E n)} (hK : IsCompact K) {Y : E n → E m} (h : Carries K Y)
    (l u : E n →ᵃ[ℝ] E m) :
    Carries K fun x => WithLp.toLp 2 fun j => min (max (Y x j) (l x j)) (u x j) := by
  refine ((h.step hK l 1).step hK u (-1)).congr fun x _ => ?_
  ext j
  change u x j + -1 * relu (-1 * ((l x j + 1 * relu (1 * (Y x j - l x j))) - u x j)) =
    min (max (Y x j) (l x j)) (u x j)
  unfold relu
  rcases le_total (Y x j) (l x j) with h1 | h1
  · rw [max_eq_right (a := 1 * (Y x j - l x j)) (by linarith), max_eq_right h1]
    rcases le_total (l x j) (u x j) with h2 | h2
    · rw [max_eq_left (by linarith), min_eq_left h2]; ring
    · rw [max_eq_right (by linarith), min_eq_right h2]; ring
  · rw [max_eq_left (a := 1 * (Y x j - l x j)) (by linarith), max_eq_left h1]
    rcases le_total (Y x j) (u x j) with h2 | h2
    · rw [max_eq_left (by linarith), min_eq_left h2]; ring
    · rw [max_eq_right (by linarith), min_eq_right h2]; ring

theorem abs_clamp_sub_le {y a b F : ℝ} (h1 : a ≤ F) (h2 : F ≤ b) :
    |min (max y a) b - F| ≤ |y - F| ∧ |min (max y a) b - F| ≤ b - a := by
  have hab := h1.trans h2
  rcases le_total y a with h | h
  · rw [max_eq_right h, min_eq_left hab, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left h]
    rcases le_total y b with h' | h'
    · rw [min_eq_left h']
      exact ⟨le_rfl, by rw [abs_le]; constructor <;> linarith⟩
    · rw [min_eq_right h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      constructor <;> linarith

/-- A finite net whose points have larger norm than the points they approximate. -/
theorem exists_outer_net [Nonempty (Fin n)] {r γ : ℝ} (hγ : 0 < γ) :
    ∃ P : Finset (E n), (∀ p ∈ P, ‖p‖ ≤ r + 1) ∧
      ∀ x ∈ closedBall (0 : E n) r, ∃ p ∈ P, ‖x‖ ≤ ‖p‖ ∧ ‖x - p‖ ≤ γ := by
  classical
  have hp : ∀ x : E n, ∃ p : E n, ‖x‖ < ‖p‖ ∧ ‖p‖ ≤ ‖x‖ + 1 ∧ ‖x - p‖ < γ := by
    intro x
    obtain ⟨e, he, hxe⟩ : ∃ e : E n, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
      by_cases hx : x = 0
      · obtain ⟨e, he⟩ := exists_norm_eq (E n) zero_le_one
        exact ⟨e, he, by simp [hx]⟩
      · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this], by
          rw [smul_smul, mul_inv_cancel₀ this, one_smul]⟩
    set τ := min 1 (γ / 2) with hτ
    have hτ0 : 0 < τ := by positivity
    have h1 : ‖(‖x‖ + τ) • e‖ = ‖x‖ + τ := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    refine ⟨(‖x‖ + τ) • e, by rw [h1]; linarith, by rw [h1]; linarith [min_le_left 1 (γ / 2)], ?_⟩
    have : x - (‖x‖ + τ) • e = -(τ • e) := by nth_rewrite 1 [hxe]; module
    rw [this, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hτ0.le]
    linarith [min_le_right 1 (γ / 2)]
  choose p h1 h2 h3 using hp
  obtain ⟨t, ht, hcov⟩ := (isCompact_closedBall (0 : E n) r).elim_nhds_subcover
    (fun x => {y | ‖y‖ < ‖p x‖ ∧ ‖y - p x‖ < γ}) (fun x _ => by
      refine IsOpen.mem_nhds ?_ ⟨h1 x, h3 x⟩
      exact (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
  refine ⟨t.image p, fun q hq => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have := ht x hx
    rw [mem_closedBall_zero_iff] at this
    linarith [h2 x]
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨p y, Finset.mem_image_of_mem p hy, hxy.1.le, hxy.2.le⟩

/-- Every continuous function is approximated on a ball by carried functions. -/
theorem exists_carries_near [Nonempty (Fin n)] {f : E n → E m} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : E n → E m, Carries (closedBall (0 : E n) r) Y ∧
      ∀ x ∈ closedBall (0 : E n) r, ∀ j, |Y x j - f x j| ≤ 4 * ε := by
  classical
  have hK := isCompact_closedBall (0 : E n) (r + 1)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  set M : ℝ := |M0| + 1 with hM
  have hMpos : 0 < M := by positivity
  have hfM : ∀ x : E n, ‖x‖ ≤ r + 1 → ∀ j, |f x j| ≤ M := fun x hx j =>
    ((abs_coord_le _ j).trans (hM0 x (by simpa using hx))).trans (by
      rw [hM]; linarith [le_abs_self M0])
  obtain ⟨δ, hδ0, hδ⟩ := uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  set N : ℝ := 4 * M / δ ^ 2 with hN
  have hN0 : 0 < N := by positivity
  set γ : ℝ := ε / (N * (r + 1)) with hγ
  have hγ0 : 0 < γ := by positivity
  let D : E n → E n → ℝ := fun p x => ‖p‖ ^ 2 - ⟪p, x⟫
  have hD : ∀ p x : E n, ‖x‖ ≤ ‖p‖ → ‖x - p‖ ^ 2 / 2 ≤ D p x := by
    intro p x h
    have h1 := norm_sub_sq_real x p
    have h2 : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 := by gcongr
    rw [real_inner_comm] at h1
    simp only [D]; linarith
  have hD' : ∀ p x : E n, ‖p‖ ≤ r + 1 → ‖x - p‖ ≤ γ → N * D p x ≤ ε := by
    intro p x h1 h2
    have h3 : D p x = ⟪p, p - x⟫ := by
      simp only [D]; rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have h4 : D p x ≤ (r + 1) * γ := by
      rw [h3]
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_sub_rev p x]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have h5 : N * ((r + 1) * γ) = ε := by rw [hγ]; field_simp
    calc N * D p x ≤ N * ((r + 1) * γ) := mul_le_mul_of_nonneg_left h4 hN0.le
      _ = ε := h5
  -- the affine brackets
  have hbr : ∀ p x : E n, ‖p‖ ≤ r + 1 → ‖x‖ ≤ ‖p‖ → ∀ j,
      |f x j - f p j| ≤ ε + N * D p x := by
    intro p x h1 h2 j
    have hDn : 0 ≤ D p x := le_trans (by positivity) (hD p x h2)
    by_cases h3 : ‖x - p‖ < δ
    · have h4 := hδ x (by simpa using h2.trans h1) p (by simpa using h1)
        (by rwa [dist_eq_norm])
      rw [dist_eq_norm] at h4
      have h5 := abs_coord_le (f x - f p) j
      rw [PiLp.sub_apply] at h5
      nlinarith [mul_nonneg hN0.le hDn]
    · push Not at h3
      have h4 : δ ^ 2 / 2 ≤ D p x := le_trans (by gcongr) (hD p x h2)
      have h5 : 2 * M = N * (δ ^ 2 / 2) := by rw [hN]; field_simp; ring
      have h6 := mul_le_mul_of_nonneg_left h4 hN0.le
      have h7 := hfM x (h2.trans h1) j
      have h8 := hfM p h1 j
      have h9 := abs_sub (f x j) (f p j)
      linarith
  let low : E n → E n →ᵃ[ℝ] E m := fun p => affOf fun j =>
    AffineMap.const ℝ _ (f p j - ε - N * ‖p‖ ^ 2) + (N • (innerSL ℝ p).toLinearMap).toAffineMap
  let upp : E n → E n →ᵃ[ℝ] E m := fun p => affOf fun j =>
    AffineMap.const ℝ _ (f p j + ε + N * ‖p‖ ^ 2) - (N • (innerSL ℝ p).toLinearMap).toAffineMap
  have hlow : ∀ p x j, low p x j = f p j - (ε + N * D p x) := by
    intro p x j
    change (f p j - ε - N * ‖p‖ ^ 2) + N * ⟪p, x⟫ = _
    simp only [D]; ring
  have hupp : ∀ p x j, upp p x j = f p j + (ε + N * D p x) := by
    intro p x j
    change (f p j + ε + N * ‖p‖ ^ 2) - N * ⟪p, x⟫ = _
    simp only [D]; ring
  obtain ⟨P, hP1, hP2⟩ := exists_outer_net (n := n) (r := r) hγ0
  suffices h : ∀ s : Finset (E n), (∀ p ∈ s, ‖p‖ ≤ r + 1) →
      ∃ Y : E n → E m, Carries (closedBall (0 : E n) r) Y ∧ ∀ x ∈ closedBall (0 : E n) r,
        (∃ p ∈ s, ‖x‖ ≤ ‖p‖ ∧ ‖x - p‖ ≤ γ) → ∀ j, |Y x j - f x j| ≤ 4 * ε by
    obtain ⟨Y, hY, h1⟩ := h P hP1
    exact ⟨Y, hY, fun x hx => h1 x hx (hP2 x hx)⟩
  intro s
  induction s using Finset.induction_on_max_value (fun p : E n => ‖p‖) with
  | empty =>
    intro _
    exact ⟨_, carries_const (isCompact_closedBall _ _) 0, fun x _ h => by simp at h⟩
  | insert p s _ hmax ih =>
    intro hs
    obtain ⟨Y, hY, h1⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    refine ⟨_, hY.clamp (isCompact_closedBall _ _) (low p) (upp p), fun x hx hq j => ?_⟩
    have hp := hs p (Finset.mem_insert_self p s)
    obtain ⟨q, hq, hq1, hq2⟩ := hq
    have hxp : ‖x‖ ≤ ‖p‖ := by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hq1
      · exact hq1.trans (hmax q hq)
    have hb := abs_le.mp (hbr p x hp hxp j)
    have hcl := abs_clamp_sub_le (y := Y x j) (a := low p x j) (b := upp p x j) (F := f x j)
      (by rw [hlow]; linarith [hb.1]) (by rw [hupp]; linarith [hb.2])
    change |min (max (Y x j) (low p x j)) (upp p x j) - f x j| ≤ 4 * ε
    rcases Finset.mem_insert.mp hq with rfl | hq
    · refine hcl.2.trans ?_
      rw [hlow, hupp]
      linarith [hD' q x hp hq2]
    · exact hcl.1.trans (h1 x hx ⟨q, hq, hq1, hq2⟩ j)

theorem norm_le_of_coord {k : ℕ} {v : E k} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |v i| ≤ a) :
    ‖v‖ ≤ (k + 1) * a := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin k, a ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = k * a ^ 2 := by simp
    _ ≤ ((k + 1) * a) ^ 2 := by
        have : (k : ℝ) ≤ (k + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg a)

/-- Extend a continuous Euclidean-valued target from a compact set coordinatewise. -/
theorem exists_continuous_extension {K : Set (E n)} (hK : IsCompact K)
    {f : E n → E m} (hf : ContinuousOn f K) :
    ∃ f' : E n → E m, Continuous f' ∧ ∀ x ∈ K, f' x = f x := by
  let f1 : C(K, Fin m → ℝ) := ⟨fun x => WithLp.ofLp (f x), (PiLp.continuous_ofLp 2 _).comp
    (continuousOn_iff_continuous_domRestrict.mp hf)⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK.isClosed f1
  refine ⟨fun x => WithLp.toLp 2 (F x), (PiLp.continuous_toLp 2 _).comp F.continuous,
    fun x hx => ?_⟩
  have := congrArg (fun G : C(K, Fin m → ℝ) => G ⟨x, hx⟩) hF
  exact congrArg (WithLp.toLp 2) this

/-- ReLU networks of width `n + m` are universal (Hanin-Sellke). -/
theorem isUniversalWidth_relu (hn : 1 ≤ n) : IsUniversalWidth relu n m (n + m) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro K hK f hf ε hε
  obtain ⟨f', hf', hff⟩ := exists_continuous_extension hK hf
  obtain ⟨r, hr0, hr⟩ := hK.isBounded.subset_closedBall_lt 0 0
  set ε' : ℝ := ε / (8 * (m + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨Y, ⟨g, hg, A, A', hA⟩, h1⟩ := exists_carries_near hf' hr0 hε'0
  refine ⟨fun x => A' (g x), ⟨_, g, A', hg, rfl⟩, fun x hx => ?_⟩
  change ‖A' (g x) - f x‖ < ε
  rw [(hA x (hr hx)).2, ← hff x hx]
  refine (norm_le_of_coord (a := 4 * ε') (by positivity) fun j => ?_).trans_lt ?_
  · rw [PiLp.sub_apply]; exact h1 x (hr hx) j
  · have : ((m : ℝ) + 1) * (4 * ε') = ε / 2 := by rw [hε']; field_simp; ring
    rw [this]; exact half_lt_self hε

end MinWidthReLU
