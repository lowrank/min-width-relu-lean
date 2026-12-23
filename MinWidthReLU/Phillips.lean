module

public import Mathlib
public import MinWidthReLU.Corrugation
public import MinWidthReLU.BorsukUlam.Main

@[expose] public section

/-!
# Phillips' submersion theorem near the zero section

Let `E` be the total space of `1 ⊕ γ` over `ℝP^(n-1)`. Its double cover is
`S^(n-1) × ℝ²`, which we identify with `{(x,τ) ∈ ℝ^n × ℝ | x ≠ 0}`; the deck
transformation is `(x,τ) ↦ (-x,-τ)` and the zero section is `|x| = 1`, `τ = 0`.
A bundle epimorphism `TE → ℝ^m` is a family `L` of surjective linear maps with
`L(-p) = -L(p)`, and a map on `E` is an even map upstairs.

`phillips` shows that every bundle epimorphism `TE → ℝ^m` yields a submersion to
`ℝ^m` on a neighborhood of the zero section. This is the case of Phillips'
theorem needed for the minimal width. It is proved by convex integration, one
coordinate direction at a time, for arbitrary `L`.
-/

namespace MinWidthReLU

open Matrix MvPolynomial
open scoped ContDiff

variable {n m : ℕ}

/-- Surjectivity is an open condition. -/
theorem isOpen_surjective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] :
    IsOpen {T : X →L[ℝ] Y | Function.Surjective T} := by
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  rw [isOpen_iff_mem_nhds]
  intro T₀ hT₀
  obtain ⟨R₀, hR₀⟩ := (T₀ : X →ₗ[ℝ] Y).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hT₀)
  let R : Y →L[ℝ] X := LinearMap.toContinuousLinearMap R₀
  have hc : Continuous fun T : X →L[ℝ] Y => (T.comp R : Y →L[ℝ] Y) :=
    continuous_id.clm_comp continuous_const
  have h1 : IsUnit (T₀.comp R : Y →L[ℝ] Y) := by
    have : (T₀.comp R : Y →L[ℝ] Y) = 1 := by
      ext y; exact LinearMap.congr_fun hR₀ y
    rw [this]; exact isUnit_one
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds h1] with T hT y
  obtain ⟨u, hu⟩ := hT
  refine ⟨R ((↑u⁻¹ : Y →L[ℝ] Y) y), ?_⟩
  have h2 : (↑u * ↑u⁻¹ : Y →L[ℝ] Y) y = y := by rw [Units.mul_inv]; rfl
  rw [hu] at h2
  exact h2

/-- A continuous odd map on the sphere is close to a smooth odd map. -/
theorem exists_smooth_odd_near {g : (Fin n → ℝ) → Fin m → ℝ}
    (hg : ContinuousOn g (unitSphere (Fin n)))
    (ho : ∀ x ∈ unitSphere (Fin n), g (-x) = -g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : (Fin n → ℝ) → Fin m → ℝ, ContDiff ℝ ∞ g' ∧ (∀ x, g' (-x) = -g' x) ∧
      ∀ x ∈ unitSphere (Fin n), ‖g' x - g x‖ ≤ ε := by
  choose q hq using fun j : Fin m => exists_poly_near ((continuousOn_pi.mp hg) j) hε
  have hev : ∀ p : MvPolynomial (Fin n) ℝ, ContDiff ℝ ∞ fun z : Fin n → ℝ => eval z p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp => simpa using hp.mul (show ContDiff ℝ ∞ fun z : Fin n → ℝ => z i by fun_prop)
  refine ⟨fun x j => (eval x (q j) - eval (-x) (q j)) / 2, ?_, ?_, ?_⟩
  · exact contDiff_pi.mpr fun j => ((hev _).sub ((hev _).comp contDiff_neg)).div_const 2
  · intro x; funext j; simp only [neg_neg, Pi.neg_apply]; ring
  · intro x hx
    have hx' : -x ∈ unitSphere (Fin n) := by
      have : ∑ i, x i ^ 2 = 1 := hx
      change ∑ i, (-x) i ^ 2 = 1
      simpa using this
    refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun j => ?_
    have h1 := hq j x hx
    have h2 := hq j (-x) hx'
    rw [ho x hx, Pi.neg_apply] at h2
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem exists_nonneg_bound {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] {K : Set X}
    (hK : IsCompact K) {g : X → Y} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨|M|, abs_nonneg M, fun x hx => (hM x hx).trans (le_abs_self M)⟩

/-- Convex integration. Prescribed partial derivatives `A_j` are attained on `K`,
up to a small error and a multiple of a function `C` close to `B`. -/
theorem exists_integrated {A : Fin n → (Fin n → ℝ) → Fin m → ℝ} {B : (Fin n → ℝ) → Fin m → ℝ}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (oA : ∀ j x, A j (-x) = -A j x)
    (hB : ContDiff ℝ ∞ B) (oB : ∀ x, B (-x) = -B x)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (s : Finset (Fin n)) :
    ∀ ε > 0, ∃ (G C : (Fin n → ℝ) → Fin m → ℝ) (φ : (Fin n → ℝ) → ℝ),
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ φ ∧
      (∀ x, G (-x) = G x) ∧ (∀ x, C (-x) = -C x) ∧ (∀ x, φ (-x) = -φ x) ∧
      ∀ x ∈ K, ‖C x - B x‖ ≤ ε ∧ ∀ j ∈ s,
        ‖fderiv ℝ G x (Pi.single j 1) - fderiv ℝ φ x (Pi.single j 1) • C x - A j x‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨0, B, 0, contDiff_const, hB, contDiff_const, by simp, oB, by simp,
      fun x _ => ⟨by simpa using hε.le, by simp⟩⟩
  | insert i s hi ih =>
    intro ε hε
    obtain ⟨G, C, φ, hG, hC, hφ, eG, oC, oφ, h⟩ := ih (ε / 2) (half_pos hε)
    have fsm : ∀ {k : ℕ} {F : (Fin n → ℝ) → Fin k → ℝ}, ContDiff ℝ ∞ F →
        ContDiff ℝ ∞ fun x => fderiv ℝ F x (Pi.single i 1) := fun hF =>
      (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have fsm' : ContDiff ℝ ∞ fun x => fderiv ℝ φ x (Pi.single i 1) :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have fG : ∀ x v, fderiv ℝ G (-x) v = -fderiv ℝ G x v := by
      intro x v
      have h1 : HasFDerivAt (fun x => G (-x))
          ((fderiv ℝ G (-x)).comp (-ContinuousLinearMap.id ℝ _)) x :=
        HasFDerivAt.comp x (hG.differentiable (by simp) (-x)).hasFDerivAt (hasFDerivAt_id x).neg
      rw [show (fun x => G (-x)) = G from funext eG] at h1
      rw [h1.fderiv]; simp
    have fφ : ∀ x v, fderiv ℝ φ (-x) v = fderiv ℝ φ x v := by
      intro x v
      have h1 : HasFDerivAt (fun x => φ (-x))
          ((fderiv ℝ φ (-x)).comp (-ContinuousLinearMap.id ℝ _)) x :=
        HasFDerivAt.comp x (hφ.differentiable (by simp) (-x)).hasFDerivAt (hasFDerivAt_id x).neg
      rw [show (fun x => φ (-x)) = fun x => -φ x from funext oφ] at h1
      have h3 := h1.unique (hφ.differentiable (by simp) x).hasFDerivAt.neg
      have h4 := congrArg (fun L => L v) h3
      simpa using h4
    -- the missing part of the derivative in the direction `i`
    let W : (Fin n → ℝ) → Fin m → ℝ := fun x =>
      A i x - fderiv ℝ G x (Pi.single i 1) + fderiv ℝ φ x (Pi.single i 1) • C x
    have hWd : ∀ x, W x = A i x - fderiv ℝ G x (Pi.single i 1) +
      fderiv ℝ φ x (Pi.single i 1) • C x := fun _ => rfl
    have hW : ContDiff ℝ ∞ W := ((hA i).sub (fsm hG)).add (fsm'.smul hC)
    have oW : ∀ x, W (-x) = -W x := fun x => by
      rw [hWd, hWd, oA, fG, fφ, oC]; module
    obtain ⟨M0, p0, hM0⟩ := exists_nonneg_bound hK hW.continuous
    obtain ⟨M1, p1, hM1⟩ := exists_nonneg_bound hK (hW.continuous_fderiv (by simp))
    obtain ⟨M2, p2, hM2⟩ := exists_nonneg_bound hK (hC.continuous_fderiv (by simp))
    obtain ⟨M3, p3, hM3⟩ := exists_nonneg_bound hK (hφ.continuous_fderiv (by simp))
    set M : ℝ := M0 + M1 + M2 + M3 * M0 + 1 with hM
    have hM' : 0 < M := by positivity
    set δ : ℝ := ε / (2 * M) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδM : δ * M = ε / 2 := by rw [hδ]; field_simp
    obtain ⟨a, b, σ, ha, hb, hσ, oa, eb, oσ, ba, bb, bσ, hder⟩ := exists_corrugation hδ0
    let c : ℝ → ℝ := fun t => t - σ t
    have hc : ContDiff ℝ ∞ c := contDiff_id.sub hσ
    have oc : ∀ t, c (-t) = -c t := fun t => by simp only [c, oσ]; ring
    have bc : ∀ t, |c t| ≤ δ := fun t => by simp only [c]; rw [abs_sub_comm]; exact bσ t
    have dc : ∀ t, deriv c t = 1 - b t * deriv a t := fun t => by
      have := (hasDerivAt_id t).sub (hσ.differentiable (by simp) t).hasDerivAt
      rw [← hder]; exact this.deriv
    have hp : ContDiff ℝ ∞ fun x : Fin n → ℝ => x i := by fun_prop
    refine ⟨fun x => G x + c (x i) • W x + a (x i) • C x, fun x => C x - b (x i) • W x,
      fun x => φ x + a (x i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hG.add ((hc.comp hp).smul hW)).add ((ha.comp hp).smul hC)
    · exact hC.sub ((hb.comp hp).smul hW)
    · exact hφ.add (ha.comp hp)
    · intro x; simp only [Pi.neg_apply, eG, oC, oW, oc, oa]; module
    · intro x; simp only [Pi.neg_apply, oC, oW, eb]; module
    · intro x; simp only [Pi.neg_apply, oφ, oa]; ring
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    constructor
    · have e : C x - b (x i) • W x - B x = (C x - B x) - b (x i) • W x := by abel
      rw [e]
      have h3 : ‖b (x i) • W x‖ ≤ δ * M0 := by
        rw [norm_smul]; exact mul_le_mul (bb _) (hM0 x hx) (norm_nonneg _) hδ0.le
      have h4 : δ * M0 ≤ δ * M :=
        mul_le_mul_of_nonneg_left (by rw [hM]; nlinarith [mul_nonneg p3 p0]) hδ0.le
      linarith [norm_sub_le (C x - B x) (b (x i) • W x)]
    · have hcomp : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasFDerivAt (fun x : Fin n → ℝ => g (x i))
          (deriv g (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
        intro g hg
        exact ((hg.differentiable (by simp) (x i)).hasDerivAt).comp_hasFDerivAt x
          (hasFDerivAt_apply i x)
      have dG := (hG.differentiable (by simp) x).hasFDerivAt
      have dC := (hC.differentiable (by simp) x).hasFDerivAt
      have dW := (hW.differentiable (by simp) x).hasFDerivAt
      have dφ := (hφ.differentiable (by simp) x).hasFDerivAt
      have d1 := (dG.add ((hcomp hc).smul dW)).add ((hcomp ha).smul dC)
      have d2 := dφ.add (hcomp ha)
      have e1 : ∀ v, fderiv ℝ (fun x => G x + c (x i) • W x + a (x i) • C x) x v =
          fderiv ℝ G x v + (c (x i) • fderiv ℝ W x v + (deriv c (x i) * v i) • W x) +
            (a (x i) • fderiv ℝ C x v + (deriv a (x i) * v i) • C x) := by
        intro v
        refine (congrArg (fun L => L v) d1.fderiv).trans ?_
        simp
      have e2 : ∀ v, fderiv ℝ (fun x => φ x + a (x i)) x v =
          fderiv ℝ φ x v + deriv a (x i) * v i := by
        intro v
        refine (congrArg (fun L => L v) d2.fderiv).trans ?_
        simp
      -- the new terms, apart from the correction `v_i W`, are small
      have small : ∀ j : Fin n, ‖c (x i) • fderiv ℝ W x (Pi.single j 1) +
          a (x i) • fderiv ℝ C x (Pi.single j 1) +
          (b (x i) * fderiv ℝ φ x (Pi.single j 1)) • W x‖ ≤ ε / 2 := by
        intro j
        have hj : ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
          by_cases hk : k = j
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
        have ap : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (T : (Fin n → ℝ) →L[ℝ] Y) {M' : ℝ}, ‖T‖ ≤ M' → ‖T (Pi.single j 1)‖ ≤ M' := by
          intro Y _ _ T M' hT
          refine (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hj (norm_nonneg _)).trans ?_)
          rwa [mul_one]
        have t1 : ‖c (x i) • fderiv ℝ W x (Pi.single j 1)‖ ≤ δ * M1 := by
          rw [norm_smul]
          exact mul_le_mul (bc _) (ap _ (hM1 x hx)) (norm_nonneg _) hδ0.le
        have t2 : ‖a (x i) • fderiv ℝ C x (Pi.single j 1)‖ ≤ δ * M2 := by
          rw [norm_smul]
          exact mul_le_mul (ba _) (ap _ (hM2 x hx)) (norm_nonneg _) hδ0.le
        have t3 : ‖(b (x i) * fderiv ℝ φ x (Pi.single j 1)) • W x‖ ≤ δ * M3 * M0 := by
          rw [norm_smul, norm_mul]
          exact mul_le_mul (mul_le_mul (bb _) (ap _ (hM3 x hx)) (norm_nonneg _) hδ0.le)
            (hM0 x hx) (norm_nonneg _) (by positivity)
        have t4 : ε / 2 = δ * M1 + δ * M2 + δ * M3 * M0 + δ * (M0 + 1) := by
          rw [← hδM, hM]; ring
        have t5 : 0 ≤ δ * (M0 + 1) := by positivity
        refine (norm_add₃_le).trans ?_
        linarith
      intro j hj
      rw [e1, e2, dc]
      by_cases hij : j = i
      · subst hij
        have e : fderiv ℝ G x (Pi.single j 1) + (c (x j) • fderiv ℝ W x (Pi.single j 1) +
              ((1 - b (x j) * deriv a (x j)) * (Pi.single j 1 : Fin n → ℝ) j) • W x) +
              (a (x j) • fderiv ℝ C x (Pi.single j 1) +
                (deriv a (x j) * (Pi.single j 1 : Fin n → ℝ) j) • C x) -
              (fderiv ℝ φ x (Pi.single j 1) + deriv a (x j) * (Pi.single j 1 : Fin n → ℝ) j) •
                (C x - b (x j) • W x) - A j x =
            (c (x j) • fderiv ℝ W x (Pi.single j 1) + a (x j) • fderiv ℝ C x (Pi.single j 1) +
              (b (x j) * fderiv ℝ φ x (Pi.single j 1)) • W x) +
            (W x - (A j x - fderiv ℝ G x (Pi.single j 1) +
              fderiv ℝ φ x (Pi.single j 1) • C x)) := by
          rw [Pi.single_eq_same]; module
        rw [e, ← hWd, sub_self, add_zero]
        linarith [small j]
      · have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hij
        have e : fderiv ℝ G x (Pi.single j 1) + (c (x i) • fderiv ℝ W x (Pi.single j 1) +
              ((1 - b (x i) * deriv a (x i)) * (Pi.single j 1 : Fin n → ℝ) i) • W x) +
              (a (x i) • fderiv ℝ C x (Pi.single j 1) +
                (deriv a (x i) * (Pi.single j 1 : Fin n → ℝ) i) • C x) -
              (fderiv ℝ φ x (Pi.single j 1) + deriv a (x i) * (Pi.single j 1 : Fin n → ℝ) i) •
                (C x - b (x i) • W x) - A j x =
            (fderiv ℝ G x (Pi.single j 1) - fderiv ℝ φ x (Pi.single j 1) • C x - A j x) +
            (c (x i) • fderiv ℝ W x (Pi.single j 1) + a (x i) • fderiv ℝ C x (Pi.single j 1) +
              (b (x i) * fderiv ℝ φ x (Pi.single j 1)) • W x) := by
          rw [Pi.single_eq_of_ne (Ne.symm hij)]; module
        rw [e]
        linarith [norm_add_le (fderiv ℝ G x (Pi.single j 1) -
          fderiv ℝ φ x (Pi.single j 1) • C x - A j x) (c (x i) • fderiv ℝ W x (Pi.single j 1) +
          a (x i) • fderiv ℝ C x (Pi.single j 1) +
              (b (x i) * fderiv ℝ φ x (Pi.single j 1)) • W x), small j, h2 j hjs]

/-- A bundle epimorphism `TE → ℝ^m`, written on the double cover of `E`. -/
structure IsFormalSubmersion
    (L : (Fin n → ℝ) × ℝ → ((Fin n → ℝ) × ℝ →L[ℝ] (Fin m → ℝ))) : Prop where
  continuousOn : ContinuousOn L {p | p.1 ≠ 0}
  neg : ∀ p : (Fin n → ℝ) × ℝ, p.1 ≠ 0 → L (-p) = -L p
  surjective : ∀ p : (Fin n → ℝ) × ℝ, p.1 ≠ 0 → Function.Surjective (L p)

/-- The zero section of `E`, on the double cover. -/
def zeroSection (n : ℕ) : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ unitSphere (Fin n) ∧ p.2 = 0}

/-- **Phillips' submersion theorem for `E`, near the zero section.** If there is a
bundle epimorphism `TE → ℝ^m`, then there is a smooth function `P` on `E` whose
restriction to a neighborhood of the zero section is a submersion to `ℝ^m`. -/
theorem phillips {L : (Fin n → ℝ) × ℝ → ((Fin n → ℝ) × ℝ →L[ℝ] (Fin m → ℝ))}
    (hL : IsFormalSubmersion L) :
    ∃ P : (Fin n → ℝ) × ℝ → Fin m → ℝ, ContDiff ℝ ∞ P ∧ (∀ p, P (-p) = P p) ∧
      ∃ U : Set ((Fin n → ℝ) × ℝ), IsOpen U ∧ zeroSection n ⊆ U ∧ (∀ p ∈ U, -p ∈ U) ∧
        ∀ p ∈ U, Function.Surjective (fderiv ℝ P p) := by
  classical
  have hS := isCompact_unitSphere (Fin n)
  have hne : ∀ x ∈ unitSphere (Fin n), x ≠ 0 := by
    rintro x hx rfl
    have : ∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2 = 1 := hx
    simp at this
  let T : (Fin n → ℝ) → ((Fin n → ℝ) × ℝ →L[ℝ] (Fin m → ℝ)) := fun x => L (x, 0)
  have hT : ContinuousOn T (unitSphere (Fin n)) :=
    hL.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => hne x hx
  have oT : ∀ x ∈ unitSphere (Fin n), T (-x) = -T x := fun x hx => by
    have := hL.neg (x, 0) (hne x hx)
    simpa [T] using this
  -- maps close to `T x` are still surjective
  obtain ⟨ρ, hρ, hsub⟩ := (hS.image_of_continuousOn hT).exists_thickening_subset_open
    (isOpen_surjective (X := (Fin n → ℝ) × ℝ) (Y := Fin m → ℝ)) (by
      rintro _ ⟨x, hx, rfl⟩; exact hL.surjective _ (hne x hx))
  set η : ℝ := ρ / (4 * (n + 1)) with hη
  have hη0 : 0 < η := by positivity
  choose A hA oA nA using fun j : Fin n => exists_smooth_odd_near (m := m)
    (g := fun x => T x (Pi.single j 1, 0)) (hT.clm_apply continuousOn_const)
    (fun x hx => by rw [oT x hx]; rfl) hη0
  obtain ⟨B, hB, oB, nB⟩ := exists_smooth_odd_near (m := m)
    (g := fun x => T x (0, 1)) (hT.clm_apply continuousOn_const)
    (fun x hx => by rw [oT x hx]; rfl) hη0
  obtain ⟨G, C, φ, hG, hC, hφ, eG, oC, oφ, h⟩ :=
    exists_integrated hA oA hB oB hS Finset.univ η hη0
  let P : (Fin n → ℝ) × ℝ → Fin m → ℝ := fun p => G p.1 + p.2 • C p.1
  have hP : ContDiff ℝ ∞ P :=
    (hG.comp contDiff_fst).add (contDiff_snd.smul (hC.comp contDiff_fst))
  have eP : ∀ p, P (-p) = P p := fun p => by
    simp only [P, Prod.fst_neg, Prod.snd_neg, eG, oC, smul_neg, neg_smul, neg_neg]
  have dP : ∀ (x v : Fin n → ℝ) (s : ℝ), fderiv ℝ P (x, 0) (v, s) = fderiv ℝ G x v + s • C x := by
    intro x v s
    have d1 : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ => G p.1)
        ((fderiv ℝ G x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) (x, 0) :=
      HasFDerivAt.comp (x, (0 : ℝ)) (hG.differentiable (by simp) x).hasFDerivAt hasFDerivAt_fst
    have d2 : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ => C p.1)
        ((fderiv ℝ C x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) (x, 0) :=
      HasFDerivAt.comp (x, (0 : ℝ)) (hC.differentiable (by simp) x).hasFDerivAt hasFDerivAt_fst
    have d3 : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ => p.2)
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) (x, 0) := hasFDerivAt_snd
    refine (congrArg (fun L => L (v, s)) (d1.add (d3.smul d2)).fderiv).trans ?_
    simp
  have hsurj : ∀ x ∈ unitSphere (Fin n), Function.Surjective (fderiv ℝ P (x, 0)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    -- shear away the multiple of `C`
    let Sh : (Fin n → ℝ) × ℝ →L[ℝ] (Fin n → ℝ) × ℝ :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).prod
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ -
          (fderiv ℝ φ x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ))
    have hSh : ∀ v s, Sh (v, s) = (v, s - fderiv ℝ φ x v) := fun v s => rfl
    have hclose : ‖(fderiv ℝ P (x, 0)).comp Sh - T x‖ < ρ := by
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
        (show 0 ≤ (n + 1) * (2 * η) by positivity) ?_)
        (show (n + 1) * (2 * η) < ρ by rw [hη]; field_simp; norm_num)
      rintro ⟨v, s⟩
      have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → ℝ) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      have hTv : T x (v, s) = ∑ j, v j • T x (Pi.single j 1, 0) + s • T x (0, 1) := by
        have : ((v, s) : (Fin n → ℝ) × ℝ) =
            ∑ j, v j • ((Pi.single j 1, 0) : (Fin n → ℝ) × ℝ) + s • ((0, 1) : (Fin n → ℝ) × ℝ) := by
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
            exact hv
          · simp [Prod.snd_sum]
        rw [this, map_add, map_sum, map_smul]
        simp only [map_smul]
      have hGv : ∀ {k : ℕ} (F : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)),
          F v = ∑ j, v j • F (Pi.single j 1) := by
        intro k F; conv_lhs => rw [hv, map_sum]
        simp only [map_smul]
      have hφv : fderiv ℝ φ x v = ∑ j, v j * fderiv ℝ φ x (Pi.single j 1) := by
        conv_lhs => rw [hv, map_sum]
        simp only [map_smul, smul_eq_mul]
      have e : ((fderiv ℝ P (x, 0)).comp Sh - T x) (v, s) =
          ∑ j, v j • ((fderiv ℝ G x (Pi.single j 1) - fderiv ℝ φ x (Pi.single j 1) • C x - A j x) +
            (A j x - T x (Pi.single j 1, 0))) + s • ((C x - B x) + (B x - T x (0, 1))) := by
        change fderiv ℝ P (x, 0) (Sh (v, s)) - T x (v, s) = _
        rw [hSh, dP, hTv, hGv (fderiv ℝ G x), hφv, sub_smul, Finset.sum_smul]
        have : ∀ j, v j • ((fderiv ℝ G x (Pi.single j 1) -
            fderiv ℝ φ x (Pi.single j 1) • C x - A j x) + (A j x - T x (Pi.single j 1, 0))) =
            v j • fderiv ℝ G x (Pi.single j 1) - (v j * fderiv ℝ φ x (Pi.single j 1)) • C x -
              v j • T x (Pi.single j 1, 0) := fun j => by module
        simp only [this, Finset.sum_sub_distrib]
        module
      rw [e]
      have hvn : ‖v‖ ≤ ‖((v, s) : (Fin n → ℝ) × ℝ)‖ := norm_fst_le (v, s)
      have hsn : ‖s‖ ≤ ‖((v, s) : (Fin n → ℝ) × ℝ)‖ := norm_snd_le (v, s)
      set ν := ‖((v, s) : (Fin n → ℝ) × ℝ)‖ with hν
      have b1 : ∀ j ∈ Finset.univ, ‖v j • ((fderiv ℝ G x (Pi.single j 1) -
          fderiv ℝ φ x (Pi.single j 1) • C x - A j x) + (A j x - T x (Pi.single j 1, 0)))‖ ≤
          ν * (2 * η) := by
        intro j _
        rw [norm_smul]
        refine mul_le_mul ((norm_le_pi_norm v j).trans hvn) ?_ (norm_nonneg _) (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        linarith [h2 j (Finset.mem_univ j), nA j x hx]
      have b2 : ‖s • ((C x - B x) + (B x - T x (0, 1)))‖ ≤ ν * (2 * η) := by
        rw [norm_smul]
        refine mul_le_mul hsn ?_ (norm_nonneg _) (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        linarith [nB x hx]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ b1) b2).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq; ring
    have h3 : Function.Surjective ((fderiv ℝ P (x, 0)).comp Sh) :=
      hsub (Metric.mem_thickening_iff.mpr ⟨T x, ⟨x, hx, rfl⟩, by rwa [dist_eq_norm]⟩)
    intro y
    obtain ⟨w, hw⟩ := h3 y
    exact ⟨Sh w, hw⟩
  have fP : ∀ p, fderiv ℝ P (-p) = -fderiv ℝ P p := by
    intro p
    have h1 : HasFDerivAt (fun x => P (-x))
        ((fderiv ℝ P (-p)).comp (-ContinuousLinearMap.id ℝ _)) p :=
      HasFDerivAt.comp p (hP.differentiable (by simp) (-p)).hasFDerivAt (hasFDerivAt_id p).neg
    rw [show (fun x => P (-x)) = P from funext eP] at h1
    rw [h1.fderiv]
    exact ContinuousLinearMap.ext fun v => by simp
  refine ⟨P, hP, eP, {p | Function.Surjective (fderiv ℝ P p)},
    isOpen_surjective.preimage (hP.continuous_fderiv (by simp)), ?_, ?_, fun p hp => hp⟩
  · rintro ⟨x, τ⟩ ⟨hx, hτ⟩
    obtain rfl : τ = 0 := hτ
    exact hsurj x hx
  · intro p hp y
    obtain ⟨w, hw⟩ := hp (-y)
    exact ⟨w, by rw [fP]; change -(fderiv ℝ P p w) = y; rw [hw, neg_neg]⟩

end MinWidthReLU
