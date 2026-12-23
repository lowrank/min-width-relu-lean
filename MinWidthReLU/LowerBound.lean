module

public import Mathlib
public import MinWidthReLU.Lift
public import MinWidthReLU.Target

@[expose] public section

/-!
# The lower bound for the minimal width
-/

namespace MinWidthReLU

theorem one_le_radonHurwitz (q : ℕ) : 1 ≤ radonHurwitz q :=
  (Nat.one_le_two_pow).trans (Nat.le_add_left _ _)

/-- The Radon-Hurwitz construction provides `R(n)` frame vectors in `ℝ^(n+1)`. -/
theorem hasFrame_R (n : ℕ) : HasFrame n (R n) := by
  have h : ∀ q, radonHurwitz q - 1 + 1 = radonHurwitz q := fun q =>
    Nat.sub_add_cancel (one_le_radonHurwitz q)
  unfold R
  rcases max_choice (radonHurwitz n) (radonHurwitz (n + 1)) with e | e <;> rw [e]
  · exact h n ▸ (hasClifford_radonHurwitz n).hasFrame
  · exact h (n + 1) ▸ (hasClifford_radonHurwitz (n + 1)).hasFrame_succ

theorem not_isUniversalWidth {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ)
    {k m m' : ℕ} (h1 : 1 ≤ m') (hmm : m' ≤ m) (hR : m' ≤ R (k + 1)) :
    ¬ IsUniversalWidth σ (k + 1) m (m' + k) := by
  intro hU
  obtain ⟨f, a, c, T⟩ := exists_target ((hasFrame_R (k + 1)).mono hR)
  set Q := unitSphere (Fin (k + 1)) ×ˢ Metric.closedBall (0 : Fin m' → ℝ) 1 with hQ
  have hc := T.pos
  let f0 : E (k + 1) → E m := fun x => pad m' m (WithLp.toLp 2 (f (WithLp.ofLp x)))
  have hf0 : Continuous f0 :=
    (pad m' m).continuous_of_finiteDimensional.comp ((PiLp.continuous_toLp 2 _).comp
      (T.cont.comp (PiLp.continuous_ofLp 2 _)))
  let a' : (Fin (k + 1) → ℝ) × (Fin m' → ℝ) → E (k + 1) := fun p => WithLp.toLp 2 (a p)
  have hK : IsCompact (a' '' Q) :=
    (isCompact_params (k + 1) m').image ((PiLp.continuous_toLp 2 _).comp T.cont_pair)
  obtain ⟨F, hF, hFf⟩ := hU _ hK f0 hf0.continuousOn (c / 16) (by positivity)
  have hF' := hF.affine_comp (proj hmm).toAffineMap
  obtain ⟨g', hg', hg'F⟩ := hF'.exists_lift hσ hm (show k + 1 ≤ m' + k by omega)
    (Nat.le_add_right m' k)
  obtain ⟨G, hG, hGi, hGd⟩ := hg'.2 _ hK (c / 16) (by positivity)
  have hcoord : ∀ {j : ℕ} (v : E j) i, |v i| ≤ ‖v‖ := fun v i => by
    simpa using PiLp.norm_apply_le v i
  refine T.not_injective_lift rfl (g := fun x i => G (WithLp.toLp 2 x) (Fin.castAdd k i))
    (h := fun x i => G (WithLp.toLp 2 x) (Fin.natAdd m' i)) ?_ ?_ ?_ ?_
  · exact continuous_pi fun i => (PiLp.continuous_apply 2 _ _).comp
      (hG.comp (PiLp.continuous_toLp 2 _))
  · exact continuous_pi fun i => (PiLp.continuous_apply 2 _ _).comp
      (hG.comp (PiLp.continuous_toLp 2 _))
  · intro x y hg hh
    have : G (WithLp.toLp 2 x) = G (WithLp.toLp 2 y) := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact congrFun hg i
      · exact congrFun hh i
    exact WithLp.toLp_injective 2 (hGi this)
  · intro p hp1 hp2
    have hp : a' p ∈ a' '' Q := ⟨p, ⟨hp1, by rwa [mem_closedBall_zero_iff]⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have e1 := hGd _ hp
    rw [dist_eq_norm] at e1
    have e2 := (hcoord (G (a' p) - g' (a' p)) (Fin.castAdd k i)).trans e1.le
    have e3 := (hcoord (F (a' p) - f0 (a' p)) (Fin.castLE hmm i)).trans (hFf _ hp).le
    have e4 : g' (a' p) (Fin.castAdd k i) = F (a' p) (Fin.castLE hmm i) :=
      congrArg (fun v : E m' => v i) (hg'F (a' p))
    have e5 : f0 (a' p) (Fin.castLE hmm i) = f (a p) i := by
      simp [f0, a', pad_apply]
    rw [PiLp.sub_apply, e4] at e2
    rw [PiLp.sub_apply, e5] at e3
    rw [Pi.sub_apply, Real.norm_eq_abs]
    change |G (a' p) (Fin.castAdd k i) - f (a p) i| ≤ c / 8
    rw [abs_le] at e2 e3 ⊢
    constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]

theorem IsUniversalWidth.mono {σ : ℝ → ℝ} {n m w w' : ℕ} (h : w ≤ w')
    (hU : IsUniversalWidth σ n m w) : IsUniversalWidth σ n m w' := by
  intro K hK f hf ε hε
  obtain ⟨F, hF, h1⟩ := hU K hK f hf ε hε
  exact ⟨F, hF.mono h, h1⟩

/-- **Theorem 1.1, lower bound.** -/
theorem lower_bound (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (hmono : Monotone σ ∨ Antitone σ) : ((n + min m (R n) : ℕ) : ℕ∞) ≤ minWidth σ n m := by
  refine le_iInf₂ fun w hw => ?_
  rw [Nat.cast_le]
  by_contra! hlt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ min m (R (k + 1)) :=
    le_min hm ((one_le_radonHurwitz _).trans (le_max_left _ _))
  exact not_isUniversalWidth hσ hmono h1 (min_le_left _ _) (min_le_right _ _)
    (hw.mono (by omega))

end MinWidthReLU
