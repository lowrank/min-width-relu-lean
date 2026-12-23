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

/-- If no function near `f` on a compact set has an injective lift to
`ℝ^(m'+k)`, then width `m'+k` is not enough for outputs in `ℝ^m`, `m' ≤ m`. -/
theorem not_isUniversalWidth_of_obstruction {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hm : Monotone σ ∨ Antitone σ) {k m m' : ℕ} (h1 : 1 ≤ m') (hmm : m' ≤ m)
    {f : (Fin (k + 1) → ℝ) → Fin m' → ℝ} (hfc : Continuous f)
    {K : Set (Fin (k + 1) → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hobs : ∀ (g : (Fin (k + 1) → ℝ) → Fin m' → ℝ) (h : (Fin (k + 1) → ℝ) → Fin k → ℝ),
      ContinuousOn g K → ContinuousOn h K → (∀ x ∈ K, ‖g x - f x‖ < ε) →
        ¬ Set.InjOn (fun x => (g x, h x)) K) :
    ¬ IsUniversalWidth σ (k + 1) m (m' + k) := by
  intro hU
  let f0 : E (k + 1) → E m := fun x => pad m' m (WithLp.toLp 2 (f (WithLp.ofLp x)))
  have hf0 : Continuous f0 :=
    (pad m' m).continuous_of_finiteDimensional.comp ((PiLp.continuous_toLp 2 _).comp
      (hfc.comp (PiLp.continuous_ofLp 2 _)))
  have hK' : IsCompact (WithLp.toLp 2 '' K : Set (E (k + 1))) :=
    hK.image (PiLp.continuous_toLp 2 _)
  obtain ⟨F, hF, hFf⟩ := hU _ hK' f0 hf0.continuousOn (ε / 4) (by positivity)
  have hF' := hF.affine_comp (proj hmm).toAffineMap
  obtain ⟨g', hg', hg'F⟩ := hF'.exists_lift hσ hm (show k + 1 ≤ m' + k by omega)
    (Nat.le_add_right m' k)
  obtain ⟨G, hG, hGi, hGd⟩ := hg'.2 _ hK' (ε / 4) (by positivity)
  have hcoord : ∀ {j : ℕ} (v : E j) i, |v i| ≤ ‖v‖ := fun v i => by
    simpa using PiLp.norm_apply_le v i
  refine hobs (fun x i => G (WithLp.toLp 2 x) (Fin.castAdd k i))
    (fun x i => G (WithLp.toLp 2 x) (Fin.natAdd m' i)) ?_ ?_ ?_ ?_
  · exact (continuous_pi fun i => (PiLp.continuous_apply 2 _ _).comp
      (hG.comp (PiLp.continuous_toLp 2 _))).continuousOn
  · exact (continuous_pi fun i => (PiLp.continuous_apply 2 _ _).comp
      (hG.comp (PiLp.continuous_toLp 2 _))).continuousOn
  · intro x hx
    have hp : WithLp.toLp 2 x ∈ (WithLp.toLp 2 '' K : Set (E (k + 1))) := ⟨x, hx, rfl⟩
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
      (half_lt_self hε)
    have e1 := hGd _ hp
    rw [dist_eq_norm] at e1
    have e2 := (hcoord (G (WithLp.toLp 2 x) - g' (WithLp.toLp 2 x)) (Fin.castAdd k i)).trans e1.le
    have e3 := (hcoord (F (WithLp.toLp 2 x) - f0 (WithLp.toLp 2 x)) (Fin.castLE hmm i)).trans
      (hFf _ hp).le
    have e4 : g' (WithLp.toLp 2 x) (Fin.castAdd k i) = F (WithLp.toLp 2 x) (Fin.castLE hmm i) :=
      congrArg (fun v : E m' => v i) (hg'F (WithLp.toLp 2 x))
    have e5 : f0 (WithLp.toLp 2 x) (Fin.castLE hmm i) = f x i := by
      simp [f0, pad_apply]
    rw [PiLp.sub_apply, e4] at e2
    rw [PiLp.sub_apply, e5] at e3
    rw [Pi.sub_apply, Real.norm_eq_abs]
    change |G (WithLp.toLp 2 x) (Fin.castAdd k i) - f x i| ≤ ε / 2
    rw [abs_le] at e2 e3 ⊢
    constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]
  · intro x _ y _ hxy
    have hg : _ = _ := congrArg Prod.fst hxy
    have hh : _ = _ := congrArg Prod.snd hxy
    have : G (WithLp.toLp 2 x) = G (WithLp.toLp 2 y) := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact congrFun hg i
      · exact congrFun hh i
    exact WithLp.toLp_injective 2 (hGi this)

theorem not_isUniversalWidth {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ)
    {k m m' : ℕ} (h1 : 1 ≤ m') (hmm : m' ≤ m) (hR : m' ≤ R (k + 1)) :
    ¬ IsUniversalWidth σ (k + 1) m (m' + k) := by
  obtain ⟨f, hf⟩ := exists_isAntipodal ((hasFrame_R (k + 1)).mono hR)
  -- the compact set is a ball containing the sphere in its interior
  have hSK : unitSphere (Fin (k + 1)) ⊆ interior (Metric.closedBall 0 2) := fun u hu =>
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (mem_ball_zero_iff.mpr ((norm_le_one_of_mem_unitSphere hu).trans_lt one_lt_two))
  obtain ⟨ε, hε, hobs⟩ := hf.not_injective_lift rfl (Set.subset_univ _) hSK
  exact not_isUniversalWidth_of_obstruction hσ hm h1 hmm
    (contDiffOn_univ.mp hf.contDiffOn).continuous (isCompact_closedBall _ _) hε hobs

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
