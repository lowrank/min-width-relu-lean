module

public import MinWidthReLU.ProjectedWidth

@[expose] public section

namespace MinWidthReLU

theorem firstSaving_le_of_projected {d p q : ℕ} {hpq : p ≤ q} (hq : 1 ≤ q)
    (hs : q < d+p) (h : ProjectedApproximation d p q hpq) : firstSaving d ≤ (p+1 : ℕ) := by
  apply firstSaving_le_of_lt (Nat.zero_lt_succ p)
  exact (minWidth_le (universal_of_projected hq h)).trans_lt (ENat.natCast_lt_natCast.mpr (by omega))

/-- A target that stays a positive coordinatewise distance from the projections
of continuous injections excludes universal approximation at that width. -/
theorem not_universal_of_projection_obstruction {d r q : ℕ} (hd : d ≤ q) (hr : r ≤ q)
    {K : Set (E d)} (hK : IsCompact K) {f : E d → E r} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) (obstruct : ∀ G : E d → E q, Continuous G → Function.Injective G →
      ¬ ∀ x ∈ K, ∀ j : Fin r, |G x (Fin.castLE hr j) - f x j| < ε) :
    ¬ IsUniversalWidth relu d r q := by
  intro hU
  obtain ⟨F,hF,hFf⟩ := hU K hK f hf (ε/3) (by positivity)
  obtain ⟨L,hL,hLF⟩ := hF.exists_lift continuous_relu (Or.inl monotone_relu) hd hr
  obtain ⟨G,hG,hGi,hGL⟩ := hL.2 K hK (ε/3) (by positivity)
  apply obstruct G hG hGi
  intro x hx j
  have e := congrArg (fun v : E r => v j) (hLF x)
  change L x (Fin.castLE hr j) = F x j at e
  have hg := (abs_coord_le (G x - L x) (Fin.castLE hr j)).trans_lt
    (show ‖G x - L x‖ < ε/3 by simpa [dist_eq_norm] using hGL x hx)
  have hf' := (abs_coord_le (F x - f x) j).trans_lt (hFf x hx)
  rw [PiLp.sub_apply, e, abs_lt] at hg
  rw [PiLp.sub_apply, abs_lt] at hf'
  rw [abs_lt]
  constructor <;> linarith [hg.1, hg.2, hf'.1, hf'.2]

/-- Regular pairs on a lower-dimensional sphere exclude exactly as many
hidden height coordinates as the dimension of that sphere. The dimension of
the Euclidean input may be larger. -/
theorem not_universal_of_fiberPairing {d r k : ℕ} (hd : d ≤ r+k)
    {K : Set (E d)} (hK : IsCompact K) {f : E d → E r} (hf : ContinuousOn f K)
    {a : (Fin (k+1) → ℝ) × (Fin r → ℝ) → E d} {c : ℝ}
    (T : FiberPairing (fun x => (f x).ofLp) K a c) :
    ¬ IsUniversalWidth relu d r (r+k) := by
  classical
  let hr := Nat.le_add_right r k
  apply not_universal_of_projection_obstruction hd hr hK hf (show 0 < c/8 by linarith [T.pos])
  intro G hG hinj hclose
  let g : E d → Fin r → ℝ := fun x j => G x (Fin.castAdd k j)
  let height : E d → Fin k → ℝ := fun x j => G x (Fin.natAdd r j)
  apply T.not_injective_lift (k := k) rfl (g := g) (h := height)
  · exact (continuous_pi fun j => (PiLp.continuous_apply 2 _ _).comp hG).continuousOn
  · exact (continuous_pi fun j => (PiLp.continuous_apply 2 _ _).comp hG).continuousOn
  · intro x _ y _ hxy hz
    apply hinj
    ext i
    exact Fin.addCases (fun j => congrFun hxy j) (fun j => congrFun hz j) i
  · intro x hx
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ c/8 by linarith [T.pos])).mpr
    intro j
    have hj : Fin.castAdd k j = Fin.castLE hr j := Fin.ext rfl
    change |G x (Fin.castAdd k j) - f x j| ≤ c/8
    rw [hj]
    exact (hclose x hx j).le

/-- Upper and lower geometric inputs at consecutive output dimensions give an
exact ordinary ReLU width. The certificate in the note takes q = 2d. -/
theorem exact_width_of_projection_bounds {d p q : ℕ} {hpq : p ≤ q} (hq : 1 ≤ q)
    (upper : ProjectedApproximation d p q hpq) (lower : ¬ IsUniversalWidth relu d (p+1) q) :
    minWidth relu d (p+1) = ((q+1 : ℕ) : ℕ∞) :=
  le_antisymm (minWidth_le (universal_of_projected hq upper)) (minWidth_ge_of_nonuniversal lower)

/-- Pair data and a projected approximation at one fewer output suffice for an
exact width. In the two division-algebra applications (d,p,k) is (11,18,3)
or (23,38,7). Here the input compactum and the pair family are explicit. -/
theorem exact_width_of_fiberPairing {d p k : ℕ} (hd : d ≤ p+1+k)
    {hpq : p ≤ p+1+k} (upper : ProjectedApproximation d p (p+1+k) hpq)
    {K : Set (E d)} (hK : IsCompact K) {f : E d → E (p+1)} (hf : ContinuousOn f K)
    {a : (Fin (k+1) → ℝ) × (Fin (p+1) → ℝ) → E d} {c : ℝ}
    (pairs : FiberPairing (fun x => (f x).ofLp) K a c) :
    minWidth relu d (p+1) = ((p+1+k+1 : ℕ) : ℕ∞) :=
  exact_width_of_projection_bounds (by omega) upper (not_universal_of_fiberPairing hd hK hf pairs)

/-- The block of input dimensions in the retraction argument. -/
theorem interval_firstSaving {d N s : ℕ} (hNs : s ≤ N)
    (hpq : N-s+1 ≤ d+N-s)
    (h : ProjectedApproximation d (N-s+1) (d+N-s) hpq) :
    firstSaving d ≤ ((N-s+2 : ℕ) : ℕ∞) := by
  exact firstSaving_le_of_projected (by omega) (by omega) h

/-- Choose the retraction parameter. The last inequality gives the slope
min(a/2,1-a) after setting t = floor(ak), including the rounding loss. -/
theorem near_power_window {k t : ℕ} (ht : 3 ≤ t) (hk : t+3 ≤ k) :
    let s := min (t/2) ((k-1)/3)
    1 ≤ s ∧ 3*s ≤ k-1 ∧ 2*s ≤ t ∧ t ≤ 3*s ∧
      (min (t:ℤ) (2*((k:ℤ)-t)) - 10 ≤ 2*(3*(s:ℤ)-t-2)) := by
  dsimp only
  simp only [min_def]
  split_ifs <;> omega

/-- A finite version of the logarithmic saving below powers of two.
The only geometric hypothesis supplies projected approximations on the indicated blocks. -/
theorem near_power_firstSaving {k t : ℕ} (ht : 3 ≤ t) (hk : t+3 ≤ k)
    (geom : ∀ s N d : ℕ, 1 ≤ s → 3*s ≤ k-1 → N = 2^k-2*s →
      N-s ≤ d → d ≤ N → ∃ hpq, ProjectedApproximation d (N-s+1) (d+N-s) hpq) :
    ∃ b : ℕ, firstSaving (2^k-t) ≤ b ∧
      min (t:ℤ) (2*((k:ℤ)-t)) - 10 ≤ 2*((2^k:ℤ)-t-b) := by
  let s := min (t/2) ((k-1)/3)
  obtain ⟨hs,h3s,h2s,hts,hsave⟩ := near_power_window ht hk
  change 1 ≤ s at hs
  change 3*s ≤ k-1 at h3s
  change 2*s ≤ t at h2s
  change t ≤ 3*s at hts
  change _ ≤ 2 * (3*(s:ℤ)-t-2) at hsave
  have hp : k < 2^k := Nat.lt_two_pow_self
  let N := 2^k-2*s
  let d := 2^k-t
  have hNd : N-s ≤ d := by dsimp [N,d]; omega
  have hdN : d ≤ N := by dsimp [N,d]; omega
  obtain ⟨hpq,hproj⟩ := geom s N d hs h3s rfl hNd hdN
  refine ⟨N-s+2, interval_firstSaving (by change s ≤ 2^k-2*s; omega) hpq hproj, ?_⟩
  have heq : (N-s+2) + 3*s = 2^k+2 := by dsimp [N]; omega
  have heq' := congrArg (fun n : ℕ => (n:ℤ)) heq
  push_cast at heq' ⊢
  omega

/-- The half-dimensional homotopy lower bound and a projected embedding at
d/2+3 prescribed outputs would squeeze the actual threshold within four. -/
theorem half_firstSaving_of_projected {h : ℕ} (hh : 3 ≤ h)
    (lower : ((h-1 : ℕ) : ℕ∞) ≤ firstSaving (2*h-2))
    {hpq : h+2 ≤ (2*h-2)+(h+2)-1}
    (upper : ProjectedApproximation (2*h-2) (h+2) ((2*h-2)+(h+2)-1) hpq) :
    ((h-1 : ℕ) : ℕ∞) ≤ firstSaving (2*h-2) ∧ firstSaving (2*h-2) ≤ ((h+3 : ℕ) : ℕ∞) :=
  ⟨lower, firstSaving_le_of_projected (by omega) (by omega) upper⟩

/-- If the threshold drops between the two dyadic neighbors, a third of
that drop is visible in at least one of the three successive differences. -/
theorem three_step_drop (a b c e lower : ℤ) (hl : lower ≤ a) :
    lower-e ≤ 3 * max (a-b) (max (b-c) (c-e)) := by
  have h₁ := le_max_left (a-b) (max (b-c) (c-e))
  have h₂ := (le_max_left (b-c) (c-e)).trans (le_max_right (a-b) _)
  have h₃ := (le_max_right (b-c) (c-e)).trans (le_max_right (a-b) _)
  omega

end MinWidthReLU
