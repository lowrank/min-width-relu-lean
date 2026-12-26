module

public import MinWidthReLU.UpperRelu

@[expose] public section

namespace MinWidthReLU

open Metric Set

private theorem RegularChange.comp {w : ℕ} {H J : E w → E w} (hj : RegularChange J)
    (hh : RegularChange H) : RegularChange (J ∘ H) := by
  refine ⟨hj.1.comp hh.1,hj.2.1.comp hh.2.1,fun x ↦ ?_⟩
  rw [fderiv_comp x (hj.1.differentiable (by norm_num)).differentiableAt
    (hh.1.differentiable (by norm_num)).differentiableAt]
  exact (hj.2.2 _).comp (hh.2.2 _)

private noncomputable def smoothGate (t x : ℝ) := (x + Real.sqrt (x^2+t^2))/2 + t*x

private theorem smoothGate_smooth {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothGate t) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x^2+t^2) := by fun_prop
  exact ((contDiff_id.add (h.sqrt (fun x => by positivity))).div_const 2).add
    (contDiff_const.mul contDiff_id)

private theorem smoothGate_deriv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < deriv (smoothGate t) x := by
  have h := (((hasDerivAt_id x).add ((((hasDerivAt_id x).pow 2).add_const (t^2)).sqrt
    (by dsimp; positivity))).div_const 2).add ((hasDerivAt_id x).const_mul t)
  change HasDerivAt (smoothGate t) _ x at h
  rw [h.deriv]
  have hsq : 0 < Real.sqrt (x^2+t^2) := Real.sqrt_pos.mpr (by positivity)
  have hbig : |x| < Real.sqrt (x^2+t^2) := by
    rw [Real.lt_sqrt (abs_nonneg x)]
    nlinarith [sq_abs x, sq_pos_of_pos ht]
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply, pow_one, mul_one]
  have hx : -1 < (2*x)/(2*Real.sqrt (x^2+t^2)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [(abs_lt.mp hbig).1]
  linarith

private theorem gate_root_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| ≤ Real.sqrt (x^2+t^2) ∧ Real.sqrt (x^2+t^2) ≤ |x|+t := by
  constructor
  · rw [Real.le_sqrt (abs_nonneg _) (by positivity)]
    nlinarith [sq_abs x, sq_nonneg t]
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) ht.le]⟩

private theorem smoothGate_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    relu x + t*x ≤ smoothGate t x ∧ smoothGate t x ≤ relu x + t*x + t/2 := by
  obtain ⟨hl,hu⟩ := gate_root_bounds ht x
  rcases le_total 0 x with hx | hx
  · simp only [relu,max_eq_left hx,abs_of_nonneg hx,smoothGate] at *
    constructor <;> linarith
  · simp only [relu,max_eq_right hx,abs_of_nonpos hx,smoothGate] at *
    constructor <;> linarith

private theorem smoothGate_bijective {t : ℝ} (ht : 0 < t) :
    Function.Bijective (smoothGate t) := by
  refine ⟨(strictMono_of_deriv_pos (smoothGate_deriv ht)).injective,fun y ↦ ?_⟩
  apply mem_range_of_exists_le_of_exists_ge (smoothGate_smooth ht).continuous
  · let x := min 0 ((y-t)/t)
    have hx : x ≤ 0 := min_le_left _ _
    have hy := (le_div_iff₀ ht).mp (min_le_right 0 ((y-t)/t))
    refine ⟨x, (smoothGate_bounds ht x).2.trans ?_⟩
    rw [relu,max_eq_right hx]
    dsimp [x] at *
    linarith
  · let x := y/t
    refine ⟨x, le_trans ?_ (smoothGate_bounds ht x).1⟩
    have hxy : t*x = y := by dsimp [x]; field_simp
    rw [hxy]; exact le_add_of_nonneg_left (le_max_right _ _)

private theorem regular_coordwise {t : ℝ} (ht : 0 < t) (w : ℕ) :
    RegularChange (coordwise (smoothGate t) : E w → E w) := by
  let G := (coordwise (smoothGate t) : E w → E w)
  have hs : ContDiff ℝ (⊤ : ℕ∞) G :=
    (contDiff_piLp 2).mpr fun i => (smoothGate_smooth ht).comp (contDiff_piLp_apply (p := 2) (i := i))
  refine ⟨hs,⟨fun x y h ↦ ?_,fun y ↦ ?_⟩,fun x v u h ↦ ?_⟩
  · ext i; exact (smoothGate_bijective ht).1 (congrArg (fun z : E w => z i) h)
  · choose x hx using fun i : Fin w => (smoothGate_bijective ht).2 (y i)
    exact ⟨WithLp.toLp 2 x,by ext i; exact hx i⟩
  · ext i
    let P := EuclideanSpace.proj (𝕜 := ℝ) i
    have h₁ := P.hasFDerivAt.comp x (hs.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have h₂ := ((smoothGate_smooth ht).differentiable (by norm_num)).differentiableAt.hasDerivAt.comp_hasFDerivAt x P.hasFDerivAt
    have hder : P.comp (fderiv ℝ G x) = deriv (smoothGate t) (x i) • P := h₁.unique h₂
    have heq := congrArg (fun D : E w →L[ℝ] ℝ => D v = D u) hder
    have hpu : P (fderiv ℝ G x v) = P (fderiv ℝ G x u) := congrArg P h
    exact mul_left_cancel₀ (smoothGate_deriv ht (x i)).ne' (Eq.mp heq hpu)

private def AmbientLimit {w : ℕ} (g : E w → E w) : Prop :=
  Continuous g ∧ ∀ K : Set (E w), IsCompact K → ∀ η > 0, ∃ H : E w → E w,
    RegularChange H ∧ ∀ x ∈ K, dist (H x) (g x) < η

private theorem AmbientLimit.comp {w : ℕ} {ψ g : E w → E w} (hψ : AmbientLimit ψ)
    (hg : AmbientLimit g) : AmbientLimit (ψ ∘ g) := by
  refine ⟨hψ.1.comp hg.1, fun K hK η hη => ?_⟩
  have hK1 : IsCompact (cthickening 1 (g '' K)) := (hK.image hg.1).cthickening
  obtain ⟨δ, hδ0, hδ⟩ := uniformContinuousOn_iff.mp
    (hK1.uniformContinuousOn_of_continuous hψ.1.continuousOn) (η / 2) (half_pos hη)
  obtain ⟨G, hG, hGd⟩ := hg.2 K hK (min δ 1) (lt_min hδ0 one_pos)
  obtain ⟨Ψ, hΨ, hΨd⟩ := hψ.2 _ hK1 (η / 2) (half_pos hη)
  refine ⟨Ψ ∘ G, hΨ.comp hG, fun x hx => ?_⟩
  have h1 := hGd x hx
  have m1 : g x ∈ cthickening 1 (g '' K) := self_subset_cthickening _ ⟨x, hx, rfl⟩
  have m2 : G x ∈ cthickening 1 (g '' K) :=
    mem_cthickening_of_dist_le _ (g x) _ _ ⟨x, hx, rfl⟩ (h1.le.trans (min_le_right _ _))
  calc dist (Ψ (G x)) (ψ (g x)) ≤ dist (Ψ (G x)) (ψ (G x)) + dist (ψ (G x)) (ψ (g x)) :=
        dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add (hΨd _ m2) (hδ _ m2 _ m1 (h1.trans_le (min_le_left _ _)))
    _ = η := add_halves η

private theorem ambient_affine {w : ℕ} (T : E w →ᵃ[ℝ] E w) : AmbientLimit T := by
  refine ⟨T.continuous_of_finiteDimensional,fun K hK ε hε => ?_⟩
  obtain ⟨b,hb,hKb⟩ := hK.isBounded.subset_closedBall_lt 0 0
  obtain ⟨s,hs,hi⟩ := exists_affine_perturbation T (ε/(b+1)) (by positivity)
  let L := T.linear.toContinuousLinearMap + s • ContinuousLinearMap.id ℝ (E w)
  have he (x : E w) : L x + T 0 = T x + s • x := by
    have h : T.linear x = T x - T 0 := by simpa using T.linear_apply_vsub x 0
    change T.linear x + s • x + T 0 = _
    rw [h]; abel
  have hL : Function.Injective L := fun x y h =>
    hi ((he x).symm.trans ((congrArg (· + T 0) h).trans (he y)))
  refine ⟨fun x => L x + T 0,⟨L.contDiff.add contDiff_const,⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun _ _ h => hL (add_right_cancel h)
  · intro y
    obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) hL (y-T 0)
    exact ⟨x,by change L x = y - T 0 at hx; change L x + T 0 = y; rw [hx]; abel⟩
  · intro x
    rw [(L.hasFDerivAt.add_const (T 0)).fderiv]
    exact hL
  · intro x hx
    have hnorm : ‖x‖ ≤ b := by simpa [mem_closedBall,dist_eq_norm] using hKb hx
    change dist (L x + T 0) (T x) < ε
    rw [he,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    have h := (lt_div_iff₀ (by positivity : 0 < b+1)).mp hs
    nlinarith [mul_le_mul_of_nonneg_left hnorm (abs_nonneg s), abs_nonneg s]

private theorem ambient_gate (w : ℕ) : AmbientLimit (coordwise relu : E w → E w) := by
  refine ⟨continuous_coordwise continuous_relu w,fun K hK ε hε => ?_⟩
  obtain ⟨b,hb,hKb⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let t := ε/(2*((w:ℝ)+1)*(b+1))
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨coordwise (smoothGate t),regular_coordwise ht w,fun x hx ↦ ?_⟩
  rw [dist_eq_norm]
  have hn : ‖x‖ ≤ b := by simpa [mem_closedBall,dist_eq_norm] using hKb hx
  apply (norm_le_of_coord (a := t*(b+1)) (by positivity) ?_).trans_lt
  · have heq : ((w:ℝ)+1)*(t*(b+1)) = ε/2 := by dsimp [t]; field_simp
    rw [heq]; exact half_lt_self hε
  · intro i
    change |smoothGate t (x i) - relu (x i)| ≤ t*(b+1)
    obtain ⟨h₁,h₂⟩ := smoothGate_bounds ht (x i)
    obtain ⟨h₃,h₄⟩ := abs_le.mp ((abs_coord_le x i).trans hn)
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₃ ht.le, mul_le_mul_of_nonneg_left h₄ ht.le]

/-- Each affine layer and activation is approximated on the common ambient
space. Only the final projection and the initial zero padding change dimension. -/
private theorem hidden_ambient {w d k : ℕ} {g : E d → E k} (hg : IsHidden relu w d k g)
    (hd : d ≤ w) : ∃ (hk : k ≤ w) (T : E w → E w), AmbientLimit T ∧
      ∀ x, proj hk (T (pad d w x)) = g x := by
  induction hg with
  | @first k hk A =>
    refine ⟨hk,coordwise relu ∘ extend hd A,(ambient_gate _).comp (ambient_affine _),fun x ↦ ?_⟩
    simp only [Function.comp_apply, proj_coordwise, proj_extend hd hk, proj_pad]
  | @next k l g _ hl A ih =>
    obtain ⟨hk,T,hT,hproj⟩ := ih
    refine ⟨hl,coordwise relu ∘ extend hk A ∘ T,(ambient_gate _).comp ((ambient_affine _).comp hT),fun x ↦ ?_⟩
    simp only [Function.comp_apply,proj_coordwise,proj_extend hk hl,hproj]

/-- The ambient change of coordinates needed for the framed-fiber obstruction
is obtained from uniform approximation on arbitrary compact sets. -/
theorem ambientProjectionDensity_of_universal {w d r : ℕ} (hd : d ≤ w) (hr : r ≤ w)
    (hu : IsUniversalWidth relu d r w) : AmbientProjectionDensity d r w := by
  intro K hK f hf ε hε
  obtain ⟨F,⟨k,g,A,hg,rfl⟩,hF⟩ := hu K hK f hf (ε/2) (half_pos hε)
  obtain ⟨hk,T,hT,hproj⟩ := hidden_ambient hg hd
  let P := (proj hr).toContinuousLinearMap
  let J := extend hk A ∘ T
  have hJ : AmbientLimit J := (ambient_affine _).comp hT
  have hpos : 0 < 2*(‖P‖+1) := by positivity
  obtain ⟨H,hH,hHJ⟩ := hJ.2 _ (hK.image (pad d w).continuous_of_finiteDimensional)
    (ε/(2*(‖P‖+1))) (div_pos hε hpos)
  refine ⟨H,hH,fun x hx ↦ ?_⟩
  let y := pad d w x
  have heq : proj hr (J y) = A (g x) := (proj_extend hk hr A (T y)).trans (congrArg A (hproj x))
  have hp : pad w r (H y) = P (H y) := by
    ext i
    simp [P,pad_apply,proj_apply,i.isLt.trans_le hr]
    rfl
  rw [hp]
  have hnorm := hHJ y ⟨x,hx,rfl⟩
  rw [dist_eq_norm,lt_div_iff₀ hpos] at hnorm
  have hgap : ‖P (H y) - P (J y)‖ < ε/2 := by
    rw [← map_sub]
    exact (P.le_opNorm _).trans_lt (by nlinarith [norm_nonneg (H y - J y)])
  have htri := dist_triangle (P (H y)) (P (J y)) (f x)
  simp only [dist_eq_norm] at htri
  change P (J y) = A (g x) at heq
  rw [heq] at hgap htri
  linarith [hF x hx]

end MinWidthReLU
