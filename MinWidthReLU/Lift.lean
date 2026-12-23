module

public import Mathlib
public import MinWidthReLU.Defs

@[expose] public section

/-!
# Networks are limits of projections of injective maps

A network of width at most `w` with continuous monotone activation is the
projection of a map into `ℝ^w` which is a locally uniform limit of continuous
injective maps.
-/

namespace MinWidthReLU

open Metric

/-- `g` is a locally uniform limit of continuous injective maps. -/
def InjLimit {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (g : X → Y) : Prop :=
  Continuous g ∧ ∀ K : Set X, IsCompact K → ∀ η > 0, ∃ G : X → Y,
    Continuous G ∧ Function.Injective G ∧ ∀ x ∈ K, dist (G x) (g x) < η

theorem InjLimit.of_injective {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {g : X → Y} (hg : Continuous g) (hi : Function.Injective g) : InjLimit g :=
  ⟨hg, fun _ _ _ hη => ⟨g, hg, hi, fun _ _ => by simpa using hη⟩⟩

theorem InjLimit.comp {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [ProperSpace Y]
    [PseudoMetricSpace Z] {ψ : Y → Z} {g : X → Y} (hψ : InjLimit ψ) (hg : InjLimit g) :
    InjLimit (ψ ∘ g) := by
  refine ⟨hψ.1.comp hg.1, fun K hK η hη => ?_⟩
  have hK1 : IsCompact (cthickening 1 (g '' K)) := (hK.image hg.1).cthickening
  obtain ⟨δ, hδ0, hδ⟩ := uniformContinuousOn_iff.mp
    (hK1.uniformContinuousOn_of_continuous hψ.1.continuousOn) (η / 2) (half_pos hη)
  obtain ⟨G, hG, hGi, hGd⟩ := hg.2 K hK (min δ 1) (lt_min hδ0 one_pos)
  obtain ⟨Ψ, hΨ, hΨi, hΨd⟩ := hψ.2 _ hK1 (η / 2) (half_pos hη)
  refine ⟨Ψ ∘ G, hΨ.comp hG, hΨi.comp hGi, fun x hx => ?_⟩
  have h1 := hGd x hx
  have m1 : g x ∈ cthickening 1 (g '' K) := self_subset_cthickening _ ⟨x, hx, rfl⟩
  have m2 : G x ∈ cthickening 1 (g '' K) :=
    mem_cthickening_of_dist_le _ (g x) _ _ ⟨x, hx, rfl⟩ (h1.le.trans (min_le_right _ _))
  calc dist (Ψ (G x)) (ψ (g x)) ≤ dist (Ψ (G x)) (ψ (G x)) + dist (ψ (G x)) (ψ (g x)) :=
        dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add (hΨd _ m2) (hδ _ m2 _ m1 (h1.trans_le (min_le_left _ _)))
    _ = η := add_halves η

/-- Adding a small multiple of the identity. -/
theorem InjLimit.of_add_smul {w : ℕ} {ψ : E w → E w} (hψ : Continuous ψ)
    (h : ∀ ε > 0, ∃ s : ℝ, |s| < ε ∧ Function.Injective fun x => ψ x + s • x) : InjLimit ψ := by
  refine ⟨hψ, fun K hK η hη => ?_⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x : E w => x) continuousOn_id
  obtain ⟨s, hs, hi⟩ := h (η / (|M| + 1)) (by positivity)
  refine ⟨_, by fun_prop, hi, fun x hx => ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [lt_div_iff₀ (by positivity)] at hs
  have h1 := (hM x hx).trans (le_abs_self M)
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg s), abs_nonneg s]

theorem continuous_coordwise {σ : ℝ → ℝ} (hσ : Continuous σ) (k : ℕ) :
    Continuous (coordwise σ : E k → E k) := by
  unfold coordwise
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => hσ.comp (PiLp.continuous_apply 2 _ i))

theorem injLimit_coordwise {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ)
    (w : ℕ) : InjLimit (coordwise σ : E w → E w) := by
  refine .of_add_smul (continuous_coordwise hσ w) fun ε hε => ?_
  have key : ∀ s : ℝ, (Function.Injective fun t => σ t + s * t) →
      Function.Injective fun x : E w => coordwise σ x + s • x := by
    intro s hs x y hxy
    ext i
    have := congrArg (fun v : E w => v i) hxy
    exact hs (by simpa [coordwise] using this)
  rcases hm with hm | hm
  · refine ⟨ε / 2, by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε, key _ ?_⟩
    exact (hm.add_strictMono (strictMono_mul_left_of_pos (half_pos hε))).injective
  · refine ⟨-(ε / 2), by rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε,
      key _ ?_⟩
    exact (hm.add_strictAnti (strictAnti_mul_left (by linarith))).injective

theorem injLimit_affine {w : ℕ} (T : E w →ᵃ[ℝ] E w) : InjLimit T := by
  refine .of_add_smul T.continuous_of_finiteDimensional fun ε hε => ?_
  have hfin : {μ : ℝ | Module.End.HasEigenvalue T.linear μ}.Finite :=
    Module.End.finite_hasEigenvalue _
  obtain ⟨μ, hμ, hμ'⟩ := ((Set.Ioo_infinite (show -ε < 0 by linarith)).sdiff hfin).nonempty
  refine ⟨-μ, by rw [abs_neg, abs_lt]; exact ⟨hμ.1, by linarith [hμ.2]⟩, fun x y hxy => ?_⟩
  by_contra hne
  refine hμ' (Module.End.hasEigenvalue_of_hasEigenvector (x := x - y)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, sub_ne_zero.mpr hne⟩)
  have h1 : T.linear (x - y) = T x - T y := by
    simpa using T.linear_apply_vsub x y
  rw [h1]
  have h2 : T x + -μ • x = T y + -μ • y := hxy
  have h3 : T x - T y - μ • (x - y) = (T x + -μ • x) - (T y + -μ • y) := by module
  exact sub_eq_zero.mp (by rw [h3, h2, sub_self])

/-- The first `k` coordinates. -/
def proj {k w : ℕ} (h : k ≤ w) : E w →ₗ[ℝ] E k where
  toFun x := WithLp.toLp 2 fun i => x (Fin.castLE h i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Extension by zero. -/
def pad (k w : ℕ) : E k →ₗ[ℝ] E w where
  toFun x := WithLp.toLp 2 fun i => if h : (i : ℕ) < k then x ⟨i, h⟩ else 0
  map_add' x y := by ext i; by_cases h : (i : ℕ) < k <;> simp [h]
  map_smul' c x := by ext i; by_cases h : (i : ℕ) < k <;> simp [h]

theorem proj_apply {k w : ℕ} (h : k ≤ w) (x : E w) (i : Fin k) :
    proj h x i = x (Fin.castLE h i) := rfl

theorem pad_apply (k w : ℕ) (x : E k) (i : Fin w) :
    pad k w x i = if h : (i : ℕ) < k then x ⟨i, h⟩ else 0 := rfl

theorem proj_pad {k w : ℕ} (h : k ≤ w) (x : E k) : proj h (pad k w x) = x := by
  ext i; rw [proj_apply, pad_apply]; simp

theorem proj_coordwise {k w : ℕ} (h : k ≤ w) (σ : ℝ → ℝ) (x : E w) :
    proj h (coordwise σ x) = coordwise σ (proj h x) := rfl

/-- An affine map between small spaces, extended to `ℝ^w`. -/
noncomputable def extend {k w : ℕ} (hk : k ≤ w) {l : ℕ} (A : E k →ᵃ[ℝ] E l) : E w →ᵃ[ℝ] E w :=
  (pad l w).toAffineMap.comp (A.comp (proj hk).toAffineMap)

theorem proj_extend {k l w : ℕ} (hk : k ≤ w) (hl : l ≤ w) (A : E k →ᵃ[ℝ] E l) (x : E w) :
    proj hl (extend hk A x) = A (proj hk x) := by
  simp [extend, proj_pad]

variable {σ : ℝ → ℝ} {w n m : ℕ}

theorem IsHidden.exists_lift (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ) (hn : n ≤ w)
    {k : ℕ} {g : E n → E k} (hg : IsHidden σ w n k g) :
    ∃ (hk : k ≤ w) (g' : E n → E w), InjLimit g' ∧ ∀ x, proj hk (g' x) = g x := by
  induction hg with
  | @first k hk A =>
    refine ⟨hk, coordwise σ ∘ extend hn A ∘ pad n w, ?_, fun x => ?_⟩
    · refine (injLimit_coordwise hσ hm w).comp ((injLimit_affine _).comp (.of_injective ?_ ?_))
      · exact (pad n w).continuous_of_finiteDimensional
      · exact Function.LeftInverse.injective (proj_pad hn)
    · simp only [Function.comp_apply, proj_coordwise, proj_extend hn hk, proj_pad]
  | @next k l g _ hl A ih =>
    obtain ⟨hk, g', h1, h2⟩ := ih
    refine ⟨hl, coordwise σ ∘ extend hk A ∘ g',
      (injLimit_coordwise hσ hm w).comp ((injLimit_affine _).comp h1), fun x => ?_⟩
    simp only [Function.comp_apply, proj_coordwise, proj_extend hk hl, h2]

/-- Every narrow network is a projection of a limit of injective maps. -/
theorem IsNetwork.exists_lift (hσ : Continuous σ) (hm : Monotone σ ∨ Antitone σ) (hn : n ≤ w)
    (hmw : m ≤ w) {F : E n → E m} (hF : IsNetwork σ w F) :
    ∃ g' : E n → E w, InjLimit g' ∧ ∀ x, proj hmw (g' x) = F x := by
  obtain ⟨k, g, A, hg, rfl⟩ := hF
  obtain ⟨hk, g', h1, h2⟩ := hg.exists_lift hσ hm hn
  exact ⟨extend hk A ∘ g', (injLimit_affine _).comp h1, fun x => by
    simp only [Function.comp_apply, proj_extend hk hmw, h2]⟩

theorem IsHidden.mono {w' : ℕ} (h : w ≤ w') {k : ℕ} {g : E n → E k} (hg : IsHidden σ w n k g) :
    IsHidden σ w' n k g := by
  induction hg with
  | first hk A => exact .first (hk.trans h) A
  | next _ hl A ih => exact .next ih (hl.trans h) A

theorem IsNetwork.mono {w' : ℕ} (h : w ≤ w') {F : E n → E m} (hF : IsNetwork σ w F) :
    IsNetwork σ w' F := by
  obtain ⟨k, g, A, hg, hF⟩ := hF
  exact ⟨k, g, A, hg.mono h, hF⟩

theorem IsNetwork.affine_comp {l : ℕ} (T : E m →ᵃ[ℝ] E l) {F : E n → E m}
    (hF : IsNetwork σ w F) : IsNetwork σ w fun x => T (F x) := by
  obtain ⟨k, g, A, hg, rfl⟩ := hF
  exact ⟨k, g, T.comp A, hg, rfl⟩

end MinWidthReLU
