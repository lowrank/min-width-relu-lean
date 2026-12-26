module

public import MinWidthReLU.GeneralPositionUpper

@[expose] public section

namespace MinWidthReLU

open Set Metric Filter
open scoped Topology

private theorem lower_linear {d q : ℕ} (A : E d →L[ℝ] E q) (hi : Function.Injective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖A x‖ := by
  obtain ⟨C,hC,hA⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  have hpos : 0 < (C:ℝ) := by exact_mod_cast hC
  refine ⟨(C:ℝ)⁻¹, inv_pos.mpr hpos, fun x ↦ ?_⟩
  have h := hA.le_mul_dist x 0
  simpa [inv_mul_le_iff₀ hpos, dist_eq_norm] using h

/-- A compact restriction of an injective C¹ immersion has a uniform lower bound
on its secant slopes, including pairs approaching the diagonal. -/
theorem compact_immersion_lower {d q : ℕ} {K : Set (E d)} (hK : IsCompact K)
    {e : E d → E q} (he : ContDiff ℝ 1 e) (hi : InjOn e K)
    (hd : ∀ x ∈ K, Function.Injective (fderiv ℝ e x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ y ∈ K, c * ‖x-y‖ ≤ ‖e x-e y‖ := by
  let P (T : Set (E d × E d)) := ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ T, c * ‖z.1-z.2‖ ≤ ‖e z.1-e z.2‖
  have h : P (K ×ˢ K) := by
    apply (hK.prod hK).induction_on (p := P)
    · exact ⟨1,zero_lt_one,fun _ h ↦ h.elim⟩
    · rintro _ _ h ⟨c,hc,hb⟩
      exact ⟨c,hc,fun z hz ↦ hb z (h hz)⟩
    · rintro _ _ ⟨c,hc,h₁⟩ ⟨b,hb,h₂⟩
      refine ⟨min c b,lt_min hc hb,fun z hz ↦ ?_⟩
      rcases hz with hz | hz
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h₁ z hz)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h₂ z hz)
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      suffices ∃ c : ℝ, 0 < c ∧
          ∀ᶠ z : E d × E d in 𝓝 (x,y), c * ‖z.1-z.2‖ ≤ ‖e z.1-e z.2‖ by
        obtain ⟨c,hc,hb⟩ := this
        exact ⟨_, mem_nhdsWithin_of_mem_nhds hb, c,hc,fun _ hz ↦ hz⟩
      by_cases hxy : x = y
      · subst y
        let A := fderiv ℝ e x
        obtain ⟨c,hc,hA⟩ := lower_linear A (hd x hx)
        refine ⟨c/2,by positivity,?_⟩
        filter_upwards [(he.hasStrictFDerivAt (x := x) one_ne_zero).isLittleO.bound
          (show 0 < c/2 by positivity)] with z hz
        have hnorm : ‖A (z.1-z.2)‖ ≤ ‖e z.1-e z.2‖ + ‖e z.1-e z.2 - A (z.1-z.2)‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le (e z.1-e z.2) (e z.1-e z.2 - A (z.1-z.2))
        change ‖e z.1-e z.2 - A (z.1-z.2)‖ ≤ c/2 * ‖z.1-z.2‖ at hz
        linarith [hA (z.1-z.2)]
      · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hm := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxy (hi hx hy h)))
        let c := ‖e x-e y‖ / (2*‖x-y‖)
        have hc : 0 < c := div_pos hm (by positivity)
        refine ⟨c,hc,?_⟩
        have hlt : c * ‖x-y‖ < ‖e x-e y‖ := by
          dsimp [c]; field_simp; nlinarith
        apply Filter.Eventually.mono _ (fun z hz => le_of_lt hz)
        apply (isOpen_lt (f := fun z : E d × E d => c * ‖z.1-z.2‖)
          (g := fun z => ‖e z.1-e z.2‖) (by fun_prop)
          ((he.continuous.comp continuous_fst).sub (he.continuous.comp continuous_snd)).norm).mem_nhds
        exact hlt
  obtain ⟨c,hc,hb⟩ := h
  exact ⟨c,hc,fun x hx y hy ↦ hb (x,y) ⟨hx,hy⟩⟩

/-- Overwrite a state one coordinate at a time. Small Lipschitz change
preserves injectivity at every intermediate step. -/
private theorem approx_short_change {d q : ℕ} {K : Set (E d)} (hK : IsCompact K)
    {f g : E d → E q} (hf : Continuous f) (hg : Continuous g) {c : ℝ} (hc : 0 < c)
    (lower : ∀ x ∈ K, ∀ y ∈ K, c*‖x-y‖ ≤ ‖f x-f y‖)
    (small : ∀ x ∈ K, ∀ y ∈ K,
      ‖(g x-f x)-(g y-f y)‖ ≤ c/(2*((q:ℝ)+1)) * ‖x-y‖)
    (hnet : NetworkApproxOn (q+1) K f) : NetworkApproxOn (q+1) K g := by
  let S (j : ℕ) (x : E d) : E q := WithLp.toLp 2 fun i => if i.val < j then g x i else f x i
  have hS (j : ℕ) : Continuous (S j) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    by_cases h : i.val < j
    · simp only [h, ite_true]; exact (PiLp.continuous_apply 2 _ i).comp hg
    · simp only [h, ite_false]; exact (PiLp.continuous_apply 2 _ i).comp hf
  have hinj (j : ℕ) : InjOn (S j) K := by
    intro x hx y hy he
    have hbound : ‖f x-f y‖ ≤ ((q:ℝ)+1)*‖(g x-f x)-(g y-f y)‖ := by
      apply norm_le_of_coord (norm_nonneg _)
      intro i
      have h := congrArg (fun v : E q => v i) he
      by_cases hi : i.val < j
      · have hgxy : g x i = g y i := by simpa [S,hi] using h
        have ha := abs_coord_le ((g x-f x)-(g y-f y)) i
        simp only [PiLp.sub_apply, hgxy] at ha ⊢
        rwa [show g y i - f x i - (g y i - f y i) = -(f x i - f y i) by ring, abs_neg] at ha
      · have hfxy : f x i = f y i := by simpa [S,hi] using h
        simp [PiLp.sub_apply,hfxy]
    have hsmall := mul_le_mul_of_nonneg_left (small x hx y hy) (by positivity : 0 ≤ (q:ℝ)+1)
    have hconst : ((q:ℝ)+1)*(c/(2*((q:ℝ)+1))*‖x-y‖) = c/2*‖x-y‖ := by
      field_simp
    rw [hconst] at hsmall
    by_contra hne
    nlinarith [lower x hx y hy, norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
  have happ (j : ℕ) (hj : j ≤ q) : NetworkApproxOn (q+1) K (S j) := by
    induction j with
    | zero =>
      have h : S 0 = f := by funext x; ext i; simp [S]
      rwa [h]
    | succ j ih =>
      let i : Fin q := ⟨j,by omega⟩
      apply networkApproxOn_replace hK (hS j) (hinj j) (hS (j+1)) i _ (ih (by omega))
      intro x l hl
      have hlj : l.val ≠ j := fun h => hl (Fin.ext h)
      by_cases h : l.val < j
      · simp [S,h,show l.val < j+1 by omega]
      · simp [S,h,show ¬ l.val < j+1 by omega]
  have h : S q = g := by funext x; ext i; simp [S,i.isLt]
  simpa only [h] using happ q le_rfl

/-- The derivative of the normalized dilation of e at x is De(t x), also
at t = 0 when the state is defined to be the tangent map at the origin. -/
private noncomputable def scaled {d q : ℕ} (e : E d → E q) (t : ℝ) : E d → E q :=
  if t = 0 then ⇑(fderiv ℝ e 0) else fun x => t⁻¹ • (e (t • x) - e 0)

private theorem scaled_deriv {d q : ℕ} {e : E d → E q} (he : ContDiff ℝ 1 e)
    (t : ℝ) (x : E d) : HasFDerivAt (scaled e t) (fderiv ℝ e (t • x)) x := by
  by_cases ht : t = 0
  · subst t
    simpa [scaled] using (fderiv ℝ e 0).hasFDerivAt (x := x)
  let L := t • ContinuousLinearMap.id ℝ (E d)
  have h := ((((he.differentiable one_ne_zero).differentiableAt (x := L x)).hasFDerivAt.comp x
    L.hasFDerivAt).sub_const (e 0)).const_smul t⁻¹
  have hlin : t⁻¹ • (fderiv ℝ e (L x)).comp L = fderiv ℝ e (t • x) := by
    ext v : 1
    simp [L,ht,smul_smul]
  rw [hlin] at h
  simp only [scaled, ht, ite_false]
  exact h

/-- A C¹ embedding of a closed ball, given by an injective immersion on the
ball, is uniformly approximable there by width q+1 ReLU networks. -/
theorem networkApproxOn_embedding {d q : ℕ} {b : ℝ} (hb : 0 < b)
    {e : E d → E q} (he : ContDiff ℝ 1 e) (hi : InjOn e (closedBall 0 b))
    (hd : ∀ x ∈ closedBall 0 b, Function.Injective (fderiv ℝ e x)) :
    NetworkApproxOn (q+1) (closedBall 0 b) e := by
  let B := closedBall (0 : E d) b
  have hB : IsCompact B := isCompact_closedBall _ _
  have hnorm {x : E d} (hx : x ∈ B) : ‖x‖ ≤ b := by simpa [B,mem_closedBall,dist_eq_norm] using hx
  have hmem {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) {x : E d} (hx : x ∈ B) : t • x ∈ B := by
    simpa [B,mem_closedBall,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀] using
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)).trans (by simpa using hnorm hx)
  obtain ⟨c₁,h₁,heL⟩ := compact_immersion_lower hB he hi hd
  obtain ⟨c₀,h₀,hD⟩ := lower_linear (fderiv ℝ e 0) (hd 0 (by simp [hb.le]))
  let c := min c₀ c₁
  have hc : 0 < c := lt_min h₀ h₁
  have lower (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : E d) (hx : x ∈ B) (y : E d) (hy : y ∈ B) :
      c*‖x-y‖ ≤ ‖scaled e t x - scaled e t y‖ := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simpa [scaled,← map_sub] using
        (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) (norm_nonneg _)).trans (hD (x-y))
    · have hsec := heL _ (hmem h.le ht.2 hx) _ (hmem h.le ht.2 hy)
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h] at hsec
      simp only [scaled,h.ne',ite_false,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
        Real.norm_eq_abs,abs_inv,abs_of_pos h,inv_mul_eq_div,le_div_iff₀ h]
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (norm_nonneg _)) h.le).trans
      linarith only [hsec]
  let μ := c/(2*((q:ℝ)+1))
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hu := hB.uniformContinuousOn_of_continuous (he.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu μ hμ
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (show 0 < η/(b+1) by positivity)
  let t (j : ℕ) : ℝ := j / ((N:ℝ)+1)
  have hden : 0 < (N:ℝ)+1 := by positivity
  have ht (j : ℕ) (hj : j ≤ N+1) : t j ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_iff₀ hden).mpr ?_⟩
    simpa only [one_mul,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hj
  have hdt (j : ℕ) (x : E d) (hx : x ∈ B) : dist (t (j+1) • x) (t j • x) < η := by
    rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    have hs : t (j+1) - t j = 1/((N:ℝ)+1) := by dsimp [t]; push_cast; ring
    rw [hs,abs_of_pos (one_div_pos.mpr hden)]
    have hη' := (lt_div_iff₀ (by positivity : 0 < b+1)).mp hN
    exact (mul_le_mul_of_nonneg_left (hnorm hx) (one_div_nonneg.mpr hden.le)).trans_lt
      (by linarith [one_div_pos.mpr hden])
  have happ (j : ℕ) (hj : j ≤ N+1) : NetworkApproxOn (q+1) B (scaled e (t j)) := by
    induction j with
    | zero => simpa [t,scaled] using networkApproxOn_linear hB (fderiv ℝ e 0)
    | succ j ih =>
      have ht₁ := ht j (by omega)
      have ht₂ := ht (j+1) hj
      apply approx_short_change hB
        (continuous_iff_continuousAt.mpr fun x => (scaled_deriv he (t j) x).continuousAt)
        (continuous_iff_continuousAt.mpr fun x => (scaled_deriv he (t (j+1)) x).continuousAt) hc
        (lower _ ht₁) _ (ih (by omega))
      intro x hx y hy
      apply (convex_closedBall (0:E d) b).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => ((scaled_deriv he (t (j+1)) z).sub (scaled_deriv he (t j) z)).hasFDerivWithinAt)
        _ hy hx
      intro z hz
      simpa only [dist_eq_norm,μ] using (hclose _ (hmem ht₂.1 ht₂.2 hz) _ (hmem ht₁.1 ht₁.2 hz) (hdt j z hz)).le
  have hlast : t (N+1) = 1 := by dsimp [t]; push_cast; exact div_self hden.ne'
  intro ε hε
  obtain ⟨F,hF,hFe⟩ := happ (N+1) le_rfl ε hε
  let T : E q →ᵃ[ℝ] E q := (AffineMap.id ℝ (E q)) + AffineMap.const ℝ _ (e 0)
  refine ⟨fun x => T (F x), hF.affine_comp T,fun x hx => ?_⟩
  have h := hFe x hx
  simp only [hlast,scaled,one_ne_zero,ite_false,inv_one,one_smul] at h
  change ‖F x + e 0 - e x‖ < ε
  rwa [show F x + e 0 - e x = F x - (e x - e 0) by abel]

/-- The geometry alone: first-coordinate projections of C¹ embeddings of
balls approximate all continuous targets. Each embedding is specified by
injectivity and injectivity of its derivative on the ball. -/
def SmoothProjectedLifts (d p q : ℕ) (hpq : p ≤ q) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ f : E d → E p, Continuous f → ∀ ε > 0,
    ∃ e : E d → E q, ContDiff ℝ 1 e ∧ InjOn e (closedBall 0 b) ∧
      (∀ x ∈ closedBall 0 b, Function.Injective (fderiv ℝ e x)) ∧
      ∀ x ∈ closedBall 0 b, ‖proj hpq (e x) - f x‖ < ε

/-- Realize a projected smooth lift by an actual ReLU network on a compact
target set, deriving the network approximation from the embedding. -/
theorem SmoothProjectedLifts.projected {d p q : ℕ} {hpq : p ≤ q}
    (lifts : SmoothProjectedLifts d p q hpq) : ProjectedApproximation d p q hpq := by
  intro K hK f hf ε hε
  obtain ⟨b,hb,hKb⟩ := hK.isBounded.subset_closedBall_lt 0 0
  obtain ⟨g,hg,hgf⟩ := exists_continuous_extension hK hf
  obtain ⟨e,he,hi,hd,hp⟩ := lifts b hb g hg ε hε
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let eK := fun x : K => e x
  have hc : Continuous eK := he.continuous.comp continuous_subtype_val
  have hinj : Function.Injective eK := fun x y h =>
    Subtype.ext (hi (hKb x.property) (hKb y.property) h)
  refine ⟨Set.range eK, isCompact_range hc,
    (hc.isClosedEmbedding hinj).toIsEmbedding.toHomeomorph,fun x ↦ ?_,fun η hη ↦ ?_⟩
  · change ‖proj hpq (e x) - f x‖ < ε
    rw [← hgf x x.property]
    exact hp x (hKb x.property)
  · obtain ⟨F,hF,hFe⟩ := networkApproxOn_embedding hb he hi hd η hη
    exact ⟨F,hF,fun x ↦ hFe x (hKb x.property)⟩

end MinWidthReLU
