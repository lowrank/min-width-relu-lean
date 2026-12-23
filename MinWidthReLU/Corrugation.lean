module

public import Mathlib
public import MinWidthReLU.HurwitzRadon

@[expose] public section

/-!
# An explicit target by corrugation

This file gives an explicit construction that avoids Phillips' submersion theorem
(see `Phillips.lean` for the proof that uses it). Given linear
maps `w_i : ℝ^n → ℝ^m` and a linear map `B : ℝ^n → ℝ^m`, we construct smooth
`G` (even), `C` (odd) and `φ` (odd) with `C ≈ B` and
`DG_x v ≈ ∑ i, x_i w_i(v) + (Dφ_x v) C(x)` on a ball. The construction adds one
coordinate at a time, using only the functions `δ sin(Nt)`, `2/(δN) cos(Nt)`
and `t + sin(2Nt)/(2N)`.
-/

namespace MinWidthReLU

open Matrix
open scoped ContDiff

/-- The one-dimensional corrugation functions. -/
theorem exists_corrugation {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ ψ σ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ σ ∧
      (∀ t, φ (-t) = -φ t) ∧ (∀ t, ψ (-t) = ψ t) ∧ (∀ t, σ (-t) = -σ t) ∧
      (∀ t, |φ t| ≤ δ) ∧ (∀ t, |ψ t| ≤ δ) ∧ (∀ t, |σ t - t| ≤ δ) ∧
      ∀ t, deriv σ t = ψ t * deriv φ t := by
  set N : ℝ := 2 / δ ^ 2 + 1 / δ with hN
  have hN0 : 0 < N := by positivity
  have h1 : 2 / (δ * N) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have : δ * (δ * N) = 2 + δ := by rw [hN]; field_simp
    linarith
  have h2 : 1 / (2 * N) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have : δ * (2 * N) = 4 / δ + 2 := by rw [hN]; field_simp; ring
    have : 0 < 4 / δ := by positivity
    linarith
  refine ⟨fun t => δ * Real.sin (N * t), fun t => 2 / (δ * N) * Real.cos (N * t),
    fun t => t + 1 / (2 * N) * Real.sin (2 * N * t), by fun_prop, by fun_prop, by fun_prop,
    fun t => by simp, fun t => by simp, fun t => by simp; ring, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h2
  · have d1 : HasDerivAt (fun t => δ * Real.sin (N * t)) (δ * (Real.cos (N * t) * N)) t := by
      have := ((hasDerivAt_id t).const_mul N).sin.const_mul δ
      simpa using this
    have d2 : HasDerivAt (fun t => t + 1 / (2 * N) * Real.sin (2 * N * t))
        (1 + 1 / (2 * N) * (Real.cos (2 * N * t) * (2 * N))) t := by
      have := (hasDerivAt_id t).add
        (((hasDerivAt_id t).const_mul (2 * N)).sin.const_mul (1 / (2 * N)))
      exact this.congr_deriv (by simp)
    rw [d1.deriv, d2.deriv, mul_assoc 2 N t, Real.cos_two_mul]
    field_simp
    ring

variable {n m : ℕ}

/-- Iterated corrugation over a set `s` of coordinates. -/
theorem exists_corrugated (w : Fin n → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (B : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (s : Finset (Fin n)) :
    ∀ ε > 0, ∃ (G C : (Fin n → ℝ) → Fin m → ℝ) (φ : (Fin n → ℝ) → ℝ),
      ContDiff ℝ 1 G ∧ ContDiff ℝ 1 C ∧ ContDiff ℝ 1 φ ∧
      (∀ x, G (-x) = G x) ∧ (∀ x, C (-x) = -C x) ∧ (∀ x, φ (-x) = -φ x) ∧
      ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) 2, ‖C x - B x‖ ≤ ε ∧
        ∀ v, ‖fderiv ℝ G x v - ∑ i ∈ s, x i • w i v - fderiv ℝ φ x v • C x‖ ≤ ε * ‖v‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨0, B, 0, contDiff_const, B.contDiff, contDiff_const, by simp, by simp, by simp,
      fun x _ => ⟨by simpa using hε.le, fun v => ?_⟩⟩
    have : 0 ≤ ε * ‖v‖ := by positivity
    simpa using this
  | insert i s hi ih =>
    intro ε hε
    obtain ⟨G, C, φ, hG, hC, hφ, eG, eC, eφ, h⟩ := ih (ε / 2) (half_pos hε)
    have hK := isCompact_closedBall (0 : Fin n → ℝ) 2
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
      (hC.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn
      (hφ.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn (w i).continuous.continuousOn
    have h0 : (0 : Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → ℝ) 2 := by simp
    have p1 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 h0)
    have p2 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 h0)
    have p3 : 0 ≤ M3 := (norm_nonneg _).trans (hM3 0 h0)
    set M : ℝ := ‖w i‖ + M1 + M3 * M2 + M3 + 1 with hM
    have hMpos : 0 < M := by positivity
    set δ : ℝ := ε / (2 * M) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδM : δ * M = ε / 2 := by rw [hδ]; field_simp
    obtain ⟨a, b, σ, ha, hb, hσ, oa, eb, oσ, ba, bb, bσ, hder⟩ := exists_corrugation hδ0
    replace ha : ContDiff ℝ 1 a := ha.of_le (by simp)
    replace hb : ContDiff ℝ 1 b := hb.of_le (by simp)
    replace hσ : ContDiff ℝ 1 σ := hσ.of_le (by simp)
    have hp : ContDiff ℝ 1 fun x : Fin n → ℝ => x i := by fun_prop
    refine ⟨fun x => G x + σ (x i) • w i x + a (x i) • C x, fun x => C x + b (x i) • w i x,
      fun x => φ x + a (x i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hG.add ((hσ.comp hp).smul (w i).contDiff)).add ((ha.comp hp).smul hC)
    · exact hC.add ((hb.comp hp).smul (w i).contDiff)
    · exact hφ.add (ha.comp hp)
    · intro x; simp [eG, eC, oσ, oa]
    · intro x; simp [eC, eb]; abel
    · intro x; simp [eφ, oa]; ring
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    constructor
    · have : C x + b (x i) • w i x - B x = (C x - B x) + b (x i) • w i x := by abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have h3 : ‖b (x i) • w i x‖ ≤ δ * M3 := by
        rw [norm_smul]; exact mul_le_mul (bb _) (hM3 x hx) (norm_nonneg _) hδ0.le
      have h4 : δ * M3 ≤ δ * M := by
        refine mul_le_mul_of_nonneg_left ?_ hδ0.le
        rw [hM]; nlinarith [norm_nonneg (w i), mul_nonneg p3 p2]
      linarith
    · intro v
      have hpd : HasFDerivAt (fun x : Fin n → ℝ => x i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
        hasFDerivAt_apply i x
      have hcomp : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → HasFDerivAt (fun x : Fin n → ℝ => g (x i))
          (deriv g (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
        intro g hg
        exact ((hg.differentiable one_ne_zero (x i)).hasDerivAt).comp_hasFDerivAt x hpd
      have dG := (hG.differentiable one_ne_zero x).hasFDerivAt
      have dC := (hC.differentiable one_ne_zero x).hasFDerivAt
      have dφ := (hφ.differentiable one_ne_zero x).hasFDerivAt
      have d1 := (dG.add ((hcomp hσ).smul (w i).hasFDerivAt)).add ((hcomp ha).smul dC)
      have d2 := dφ.add (hcomp ha)
      have e1 : fderiv ℝ (fun x => G x + σ (x i) • w i x + a (x i) • C x) x v =
          fderiv ℝ G x v + (σ (x i) • w i v + (deriv σ (x i) * v i) • w i x) +
            (a (x i) • fderiv ℝ C x v + (deriv a (x i) * v i) • C x) := by
        refine (congrArg (fun L => L v) d1.fderiv).trans ?_
        simp
      have e2 : fderiv ℝ (fun x => φ x + a (x i)) x v = fderiv ℝ φ x v + deriv a (x i) * v i := by
        refine (congrArg (fun L => L v) d2.fderiv).trans ?_
        simp
      rw [e1, e2, Finset.sum_insert hi, hder]
      have key : fderiv ℝ G x v + (σ (x i) • w i v + (b (x i) * deriv a (x i) * v i) • w i x) +
            (a (x i) • fderiv ℝ C x v + (deriv a (x i) * v i) • C x) -
            (x i • w i v + ∑ j ∈ s, x j • w j v) -
            (fderiv ℝ φ x v + deriv a (x i) * v i) • (C x + b (x i) • w i x) =
          (fderiv ℝ G x v - ∑ j ∈ s, x j • w j v - fderiv ℝ φ x v • C x) +
            ((σ (x i) - x i) • w i v + a (x i) • fderiv ℝ C x v -
              (b (x i) * fderiv ℝ φ x v) • w i x) := by
        module
      rw [key]
      refine (norm_add_le _ _).trans ?_
      have t1 : ‖(σ (x i) - x i) • w i v‖ ≤ δ * (‖w i‖ * ‖v‖) := by
        rw [norm_smul]
        exact mul_le_mul (bσ _) ((w i).le_opNorm v) (norm_nonneg _) hδ0.le
      have t2 : ‖a (x i) • fderiv ℝ C x v‖ ≤ δ * (M1 * ‖v‖) := by
        rw [norm_smul]
        exact mul_le_mul (ba _) (((fderiv ℝ C x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hM1 x hx) (norm_nonneg _))) (norm_nonneg _) hδ0.le
      have t3 : ‖(b (x i) * fderiv ℝ φ x v) • w i x‖ ≤ δ * (M2 * ‖v‖) * M3 := by
        rw [norm_smul, norm_mul]
        refine mul_le_mul (mul_le_mul (bb _) (((fderiv ℝ φ x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hM2 x hx) (norm_nonneg _))) (norm_nonneg _) hδ0.le)
          (hM3 x hx) (norm_nonneg _) (by positivity)
      have t4 : ‖(σ (x i) - x i) • w i v + a (x i) • fderiv ℝ C x v -
              (b (x i) * fderiv ℝ φ x v) • w i x‖ ≤ ε / 2 * ‖v‖ := by
        refine (norm_sub_le _ _).trans ?_
        have t5 := norm_add_le ((σ (x i) - x i) • w i v) (a (x i) • fderiv ℝ C x v)
        have t6 : ε / 2 * ‖v‖ = δ * (‖w i‖ * ‖v‖) + δ * (M1 * ‖v‖) + δ * (M2 * ‖v‖) * M3
            + δ * ((M3 + 1) * ‖v‖) := by
          rw [← hδM, hM]; ring
        have t7 : 0 ≤ δ * ((M3 + 1) * ‖v‖) := by positivity
        linarith
      have := h2 v
      linarith

end MinWidthReLU
