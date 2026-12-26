module

public import MinWidthReLU.UpperRelu

@[expose] public section

namespace MinWidthReLU

open Set Metric Module
open scoped ENNReal

/-- A single small vector avoids the secant slopes of countably many differentiable
maps. Each exceptional set has Hausdorff dimension at most twice the input dimension. -/
private theorem avoid_secant_slopes {d q : ℕ} (hq : 2 * d < q) (i : Fin d)
    (g : ℕ → E d → E q) (hg : ∀ n, Differentiable ℝ (g n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : E q, ‖a‖ < δ ∧ ∀ n x y, x i ≠ y i →
      g n x + x i • a ≠ g n y + y i • a := by
  let D : Set (E d × E d) := {z | z.1 i ≠ z.2 i}
  let slope (n : ℕ) (z : E d × E d) : E q :=
    (z.1 i - z.2 i)⁻¹ • (g n z.2 - g n z.1)
  have hs (n : ℕ) : DifferentiableOn ℝ (slope n) D := by
    intro z hz
    have hden : z.1 i - z.2 i ≠ 0 := sub_ne_zero.mpr hz
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable
    exact (((hcoord.comp differentiable_fst).sub (hcoord.comp differentiable_snd)).differentiableAt.inv hden).differentiableWithinAt.smul
      (((hg n).comp differentiable_snd).sub ((hg n).comp differentiable_fst)).differentiableAt.differentiableWithinAt
  have hdim : dimH (⋃ n, slope n '' D) ≤ (2 * d : ℕ) := by
    rw [dimH_iUnion]
    refine iSup_le fun n ↦ ((hs n).dimH_image_le.trans (dimH_mono (subset_univ D))).trans ?_
    simp [Real.dimH_univ_eq_finrank, Module.finrank_prod, E, two_mul]
  have hq' : (↑(2 * d) : ℝ≥0∞) < (finrank ℝ (E q) : ℝ≥0∞) := by
    simpa [E] using (Nat.cast_lt (α := ℝ≥0∞)).mpr hq
  obtain ⟨a, ha⟩ := (dense_compl_of_dimH_lt_finrank (hdim.trans_lt hq')).exists_mem_open
    (isOpen_ball (x := (0 : E q)) (ε := δ)) (nonempty_ball.mpr hδ)
  have hgood : a ∉ ⋃ n, slope n '' D := by aesop
  have hball : a ∈ ball 0 δ := by aesop
  refine ⟨a, by simpa [dist_eq_norm] using hball, fun n x y hxy he ↦ ?_⟩
  apply hgood (mem_iUnion.mpr ⟨n, (x,y), hxy, ?_⟩)
  have heq : (x i - y i) • a = g n y - g n x := by
    rw [sub_smul]
    calc
      x i • a - y i • a =
          (g n x + x i • a) - (g n x + y i • a) := by abel
      _ = g n y - g n x := by rw [he]; abel
  change (x i - y i)⁻¹ • (g n y - g n x) = a
  rw [← heq, inv_smul_smul₀ (sub_ne_zero.mpr hxy)]

/-- All the maps in a countable family admit the same arbitrarily small linear
perturbation making them injective when the target dimension exceeds 2d. -/
theorem exists_injective_linear_perturbation {d q : ℕ} (hq : 2 * d < q)
    (f : ℕ → E d → E q) (hf : ∀ n, Differentiable ℝ (f n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : E d →L[ℝ] E q, (∀ x, ‖A x‖ ≤ δ * ‖x‖) ∧
      ∀ n, Function.Injective (fun x ↦ f n x + A x) := by
  have step (k : ℕ) (hk : k ≤ d) (ε : ℝ) (hε : 0 < ε) :
      ∃ A : E d →L[ℝ] E q, (∀ x, ‖A x‖ ≤ ε * ‖x‖) ∧
        ∀ n (x y : E d), (∀ i : Fin d, k ≤ i.val → x i = y i) →
          f n x + A x = f n y + A y → x = y := by
    induction k generalizing ε with
    | zero =>
      exact ⟨0, fun x ↦ by simp [mul_nonneg hε.le (norm_nonneg x)],
        fun _ x y h _ ↦ by ext i; exact h i (Nat.zero_le _)⟩
    | succ k ih =>
      let i : Fin d := ⟨k, by omega⟩
      obtain ⟨A,hA,hinj⟩ := ih (by omega) (ε / 2) (by positivity)
      let g (n : ℕ) (x : E d) := f n x + A x
      obtain ⟨a,ha,havoid⟩ := avoid_secant_slopes hq i g (fun n ↦ (hf n).add A.differentiable)
        (show 0 < ε/2 by positivity)
      let A' := A + (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight a
      refine ⟨A', fun x ↦ ?_, fun n x y htail he ↦ ?_⟩
      · change ‖A x + x i • a‖ ≤ ε * ‖x‖
        calc
          _ ≤ ‖A x‖ + ‖x i • a‖ := norm_add_le _ _
          _ ≤ ε / 2 * ‖x‖ + ‖x‖ * (ε/2) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (hA x) (mul_le_mul (abs_coord_le x i) ha.le (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      · change f n x + (A x + x i • a) = f n y + (A y + y i • a) at he
        rw [← add_assoc, ← add_assoc] at he
        have hi : x i = y i := by
          by_contra h
          exact havoid n x y h he
        rw [hi] at he
        refine hinj n x y (fun j hj ↦ ?_) (add_right_cancel he)
        by_cases e : j.val = k
        · exact (show j = i from Fin.ext e) ▸ hi
        · exact htail j (by omega)
  obtain ⟨A,hA,hinj⟩ := step d le_rfl δ hδ
  exact ⟨A,hA,fun n x y he ↦ hinj n x y (fun i hi ↦ (i.isLt.not_ge hi).elim) he⟩

end MinWidthReLU
