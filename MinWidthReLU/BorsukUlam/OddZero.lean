module

public import Mathlib
public import MinWidthReLU.BorsukUlam.Division
public import MinWidthReLU.BorsukUlam.Eigenvector

@[expose] public section

/-!
# Real zeros of generic deformations of odd degree

For `d` odd and `deg h_j ≤ d`, the system `∏_{k<d} (z_j - k) + s h_j(z) = 0`
has a real solution for all but finitely many real `s`.
-/

namespace MinWidthReLU

open MvPolynomial Module Filter Topology

variable {n d : ℕ}

theorem eval_grid (z : Fin n → ℝ) (j : Fin n) :
    eval z (grid d j) = ∏ k ∈ Finset.range d, (z j - k) := by
  simp [grid, map_prod]

/-- The grid points persist as zeros for small `s`. -/
theorem exists_branch (h : Fin n → MvPolynomial (Fin n) ℝ) (a : Fin n → Fin d) :
    ∃ z : ℝ → Fin n → ℝ, Tendsto z (𝓝 0) (𝓝 fun i => ((a i : ℕ) : ℝ)) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, eval (z s) (grid d j + C s * h j) = 0 := by
  classical
  set p : Fin n → ℝ := fun i => ((a i : ℕ) : ℝ) with hp
  let F : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun x j => eval x.2 (grid d j) + x.1 * eval x.2 (h j)
  have hev : ∀ q : MvPolynomial (Fin n) ℝ, ContDiff ℝ 1 fun z : Fin n → ℝ => eval z q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p i hp => simpa using hp.mul (show ContDiff ℝ 1 fun z : Fin n → ℝ => z i by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun j =>
    ((hev _).comp contDiff_snd).add (contDiff_fst.mul ((hev _).comp contDiff_snd))
  have hdF : HasStrictFDerivAt F (fderiv ℝ F (0, p)) (0, p) :=
    hF.contDiffAt.hasStrictFDerivAt one_ne_zero
  let c : Fin n → ℝ := fun j => ∏ k ∈ (Finset.range d).erase (a j), (p j - k)
  have hc : ∀ j, c j ≠ 0 := by
    intro j
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    rw [sub_ne_zero]
    exact fun e => (Finset.mem_erase.mp hk).1 (Nat.cast_injective e).symm
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.piCongrRight fun j =>
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (c j) (hc j))
  have h1 : HasFDerivAt (fun z => F (0, z)) (fderiv ℝ F (0, p) ∘L .inr ℝ ℝ (Fin n → ℝ)) p :=
    HasFDerivAt.comp p hdF.hasFDerivAt (hasFDerivAt_prodMk_right (0 : ℝ) p)
  have h2 : HasFDerivAt (fun z => F (0, z)) (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) p := by
    rw [hasFDerivAt_pi']
    intro j
    have h3 : HasDerivAt (fun t : ℝ => ∏ k ∈ Finset.range d, (t - k)) (c j) (p j) := by
      have hj : ((a j : ℕ)) ∈ Finset.range d := Finset.mem_range.mpr (a j).2
      have : (fun t : ℝ => ∏ k ∈ Finset.range d, (t - k)) =
          fun t : ℝ => (t - p j) * ∏ k ∈ (Finset.range d).erase (a j), (t - (k : ℝ)) := by
        funext t; rw [← Finset.mul_prod_erase _ _ hj]
      rw [this]
      have h4 : DifferentiableAt ℝ
          (fun t : ℝ => ∏ k ∈ (Finset.range d).erase (a j), (t - (k : ℝ))) (p j) := by
        fun_prop
      have := ((hasDerivAt_id (p j)).sub_const (p j)).mul h4.hasDerivAt
      exact this.congr_deriv (by simp [c])
    have h5 := h3.comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℝ) j p)
    have h6 : (fun z : Fin n → ℝ => F (0, z) j) =
        (fun t : ℝ => ∏ k ∈ Finset.range d, (t - k)) ∘ fun z => z j := by
      funext z; simp [F, eval_grid]
    rw [h6]
    refine h5.congr_fderiv ?_
    ext v
    simp [e, mul_comm]
  have hinv : (fderiv ℝ F (0, p) ∘L .inr ℝ ℝ (Fin n → ℝ)).IsInvertible := by
    rw [h1.unique h2]; exact ⟨e, rfl⟩
  refine ⟨hdF.implicitFunctionOfProdDomain hinv, hdF.tendsto_implicitFunctionOfProdDomain hinv, ?_⟩
  have h0 : F (0, p) = 0 := by
    funext j
    simp only [F, eval_grid, zero_mul, add_zero, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (a j).2) (sub_self _)
  filter_upwards [hdF.eventually_apply_implicitFunctionOfProdDomain hinv] with s hs j
  have := congrFun (hs.trans h0) j
  simpa [F] using this

theorem boxPoly_eq_zero_of_eval (c : (Fin n → Fin d) → ℝ)
    (h : ∀ a : Fin n → Fin d, eval (fun i => ((a i : ℕ) : ℝ)) (boxPoly n d c) = 0) : c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · funext a
      have := h a
      rw [boxPoly_apply] at this
      have h1 : boxExp a = 0 := Subsingleton.elim _ _
      simpa [Fintype.sum_unique, Subsingleton.elim a default, h1, Subsingleton.elim (boxExp default) 0]
        using this
    · funext a; exact (a ⟨0, hn⟩).elim0
  have h0 : boxPoly n d c = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range d).image fun k : ℕ => (k : ℝ)) (fun i => ?_) (fun x hx => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
        boxPoly_apply, degreeOf_lt_iff hd]
      intro m hm
      obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp (support_sum hm)
      have := support_smul ha
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at this
      rw [this]; exact (a i).2
    · choose k hk hkx using fun i => Finset.mem_image.mp (hx i)
      have := h fun i => ⟨k i, Finset.mem_range.mp (hk i)⟩
      simpa [hkx] using this
  funext a
  have h1 : (boxPoly n d c).coeff (boxExp a) = c a := by
    rw [boxPoly_apply, coeff_sum, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [coeff_smul, coeff_monomial, ite_eq_right, smul_zero]
      intro e
      apply hb
      funext i
      have := DFunLike.congr_fun e i
      exact Fin.ext (by simpa [boxExp] using this)
    · simp
  rw [← h1, h0]; simp

/-- Functions of the form `p(s) / δ(s)^k` off the zeros of `δ`. -/
def RatIn (δ : Polynomial ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (p : Polynomial ℝ) (k : ℕ), ∀ s, δ.eval s ≠ 0 → f s = p.eval s / δ.eval s ^ k

namespace RatIn

variable {δ : Polynomial ℝ} {f g : ℝ → ℝ}

theorem const (c : ℝ) : RatIn δ fun _ => c := ⟨Polynomial.C c, 0, by simp⟩

theorem mul (hf : RatIn δ f) (hg : RatIn δ g) : RatIn δ fun s => f s * g s := by
  obtain ⟨p, k, hp⟩ := hf
  obtain ⟨q, l, hq⟩ := hg
  refine ⟨p * q, k + l, fun s hs => ?_⟩
  simp only [hp s hs, hq s hs, Polynomial.eval_mul, pow_add]; field_simp

theorem add (hf : RatIn δ f) (hg : RatIn δ g) : RatIn δ fun s => f s + g s := by
  obtain ⟨p, k, hp⟩ := hf
  obtain ⟨q, l, hq⟩ := hg
  refine ⟨p * δ ^ l + q * δ ^ k, k + l, fun s hs => ?_⟩
  simp only [hp s hs, hq s hs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    pow_add]
  field_simp

theorem sub (hf : RatIn δ f) (hg : RatIn δ g) : RatIn δ fun s => f s - g s := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ t, RatIn δ (f i)) :
    RatIn δ fun s => ∑ i ∈ t, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem eq_zero (hf : RatIn δ f) (h0 : δ.eval 0 ≠ 0) (h : ∀ᶠ s in 𝓝 (0 : ℝ), f s = 0) :
    ∀ s, δ.eval s ≠ 0 → f s = 0 := by
  obtain ⟨p, k, hp⟩ := hf
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), δ.eval s ≠ 0 :=
    δ.continuous.continuousAt.eventually_ne h0
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), p.eval s = 0 := by
    filter_upwards [h, h1] with s hs hd
    have := hp s hd
    rw [hs, eq_comm, div_eq_zero_iff] at this
    exact this.resolve_right (pow_ne_zero _ hd)
  have h3 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    obtain ⟨l, u, hlu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h2
    exact (Set.Ioo_infinite (hlu.1.trans hlu.2)).mono hs
  intro s hs
  rw [hp s hs, h3]; simp

end RatIn

/-- For all but finitely many `s` the deformed system has a real zero. -/
theorem exists_zero_deformed (hd : Odd d) (h : Fin n → MvPolynomial (Fin n) ℝ)
    (hh : ∀ j, (h j).totalDegree ≤ d) :
    ∃ δ : Polynomial ℝ, δ ≠ 0 ∧ ∀ s, δ.eval s ≠ 0 → ∃ z : Fin n → ℝ,
      ∀ j, ∏ k ∈ Finset.range d, (z j - k) + s * eval z (h j) = 0 := by
  classical
  obtain ⟨δ, red, hδ0, hrat, hdiv⟩ := exists_division hd.pos h hh
  have hδ1 : δ.eval 0 ≠ 0 := by rw [hδ0]; exact one_ne_zero
  refine ⟨δ, fun e => by simp [e] at hδ0, ?_⟩
  set D := n * d + 2 with hD
  choose z hz0 hz using fun a : Fin n → Fin d => exists_branch h a
  -- evaluation at the persisting points is injective on box polynomials
  have hinj : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ c : (Fin n → Fin d) → ℝ,
      (∀ a, eval (z a s) (boxPoly n d c) = 0) → c = 0 := by
    let V : ℝ → Matrix (Fin n → Fin d) (Fin n → Fin d) ℝ := fun s =>
      Matrix.of fun a b => eval (z a s) (monomial (boxExp b) (1 : ℝ))
    let V0 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℝ :=
      Matrix.of fun a b => eval (fun i => ((a i : ℕ) : ℝ)) (monomial (boxExp b) (1 : ℝ))
    have hVt : Tendsto V (𝓝 0) (𝓝 V0) := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
      exact ((MvPolynomial.continuous_eval _).tendsto _).comp (hz0 a)
    have hmv : ∀ (y : (Fin n → Fin d) → Fin n → ℝ) (c : (Fin n → Fin d) → ℝ),
        (Matrix.of fun a b => eval (y a) (monomial (boxExp b) (1 : ℝ))).mulVec c =
          fun a => eval (y a) (boxPoly n d c) := by
      intro y c; funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, boxPoly_apply, map_sum, smul_eval]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hV0 : V0.det ≠ 0 := by
      intro hdet
      obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      refine hc (boxPoly_eq_zero_of_eval c fun a => ?_)
      rw [hmv] at hc0; exact congrFun hc0 a
    have hdet : ∀ᶠ s in 𝓝 (0 : ℝ), (V s).det ≠ 0 :=
      ((Continuous.matrix_det continuous_id).tendsto V0 |>.comp hVt).eventually_ne hV0
    filter_upwards [hdet] with s hs c hc
    by_contra hne
    exact hs (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, by rw [hmv]; funext a; exact hc a⟩)
  have hroot : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a j, eval (z a s) (grid d j + C s * h j) = 0 :=
    eventually_all.mpr hz
  have hgood : ∀ᶠ s in 𝓝 (0 : ℝ), δ.eval s ≠ 0 := δ.continuous.continuousAt.eventually_ne hδ1
  -- for small `s`, two polynomials with equal values at the points have equal remainders
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v : MvPolynomial (Fin n) ℝ, v.totalDegree ≤ D →
      ∀ c, (∀ a, eval (z a s) v = eval (z a s) (boxPoly n d c)) → red s v = c := by
    filter_upwards [hinj, hroot, hgood] with s h1 h2 h3 v hv c hc
    obtain ⟨q, hq⟩ := hdiv s h3 v hv
    rw [← sub_eq_zero]
    refine h1 _ fun a => ?_
    have h4 := congrArg (eval (z a s)) hq
    simp only [map_add, map_sum, map_mul, eval_C] at h4 h2
    rw [map_sub, map_sub, ← hc a, h4]
    simp [h2]
  have hsmall' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v : MvPolynomial (Fin n) ℝ, v.totalDegree ≤ D →
      ∀ a, eval (z a s) v = eval (z a s) (boxPoly n d (red s v)) := by
    filter_upwards [hroot, hgood] with s h2 h3 v hv a
    obtain ⟨q, hq⟩ := hdiv s h3 v hv
    have h4 := congrArg (eval (z a s)) hq
    simp only [map_add, map_sum, map_mul, eval_C] at h4 h2
    rw [h4]; simp [h2]
  have hR : ∀ v a, RatIn δ fun s => red s v a := fun v a => by
    obtain ⟨p, hp⟩ := hrat v a
    exact ⟨p, 1, fun s _ => by simp only [hp s, pow_one]⟩
  have hbox : ∀ i c, (X i * boxPoly n d c).totalDegree ≤ n * d + 1 := fun i c =>
    (totalDegree_mul _ _).trans (by
      have := boxPoly_totalDegree_le (n := n) (d := d) c
      rw [totalDegree_X]; omega)
  -- the three identities, for all good `s`
  have id1 : ∀ s, δ.eval s ≠ 0 → ∀ c, red s (boxPoly n d c) = c := by
    intro s hs c; funext a
    refine sub_eq_zero.mp (((hR (boxPoly n d c) a).sub (RatIn.const (c a))).eq_zero hδ1 ?_ s hs)
    filter_upwards [hsmall] with s h1
    rw [h1 _ ((boxPoly_totalDegree_le c).trans (by omega)) c fun _ => rfl, sub_self]
  have id2 : ∀ s, δ.eval s ≠ 0 → ∀ j, red s (grid d j + C s * h j) = 0 := by
    intro s hs j; funext a
    have hrw : ∀ s, red s (grid d j + C s * h j) a = red s (grid d j) a + s * red s (h j) a := by
      intro s; rw [← MvPolynomial.smul_eq_C_mul]; simp
    have hs' : RatIn δ fun s => s := ⟨Polynomial.X, 0, by simp⟩
    have := (hR (grid d j) a).add (hs'.mul (hR (h j) a))
    rw [hrw]
    refine this.eq_zero hδ1 ?_ s hs
    filter_upwards [hsmall, hroot] with s h1 h2
    rw [← hrw, h1 _ ?_ 0 fun a => by rw [h2 a j]; simp]
    · rfl
    · have hdD : d ≤ D := by
        have : 0 < n := j.pos
        nlinarith
      refine (totalDegree_add _ _).trans (max_le ((grid_totalDegree_le d j).trans hdD) ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; exact (hh j).trans hdD
  have id3 : ∀ s, δ.eval s ≠ 0 → ∀ i (v : MvPolynomial (Fin n) ℝ), v.totalDegree + 1 ≤ D →
      red s (X i * v) = red s (X i * boxPoly n d (red s v)) := by
    intro s hs i v hv; funext a
    have hrw : ∀ s, red s (X i * boxPoly n d (red s v)) a =
        ∑ b, red s v b * red s (X i * monomial (boxExp b) 1) a := by
      intro s
      simp only [boxPoly_apply (red s v), Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have := (hR (X i * v) a).sub (RatIn.sum Finset.univ fun b _ =>
      (hR v b).mul (hR (X i * monomial (boxExp b) 1) a))
    refine sub_eq_zero.mp ?_
    rw [hrw]
    refine this.eq_zero hδ1 ?_ s hs
    filter_upwards [hsmall, hsmall'] with s h1 h2
    rw [← hrw, sub_eq_zero]
    refine congrFun (h1 (X i * v) ((totalDegree_mul _ _).trans
      (by rw [totalDegree_X]; omega)) _ fun b => ?_) a
    rw [← h2 (X i * boxPoly n d (red s v)) ((hbox i _).trans (by omega)) b, map_mul, map_mul, ← h2 v (by omega) b]
  intro s hs
  -- commuting multiplication operators on the dual of the box space
  let Mop : Fin n → ((Fin n → Fin d) → ℝ) →ₗ[ℝ] ((Fin n → Fin d) → ℝ) := fun i =>
    red s ∘ₗ LinearMap.mulLeft ℝ (X i) ∘ₗ boxPoly n d
  have hMop : ∀ i c, Mop i c = red s (X i * boxPoly n d c) := fun i c => rfl
  have hcomm : ∀ i j c, Mop i (Mop j c) = Mop j (Mop i c) := by
    intro i j c
    have hb := hbox
    rw [hMop i, hMop j, hMop j, hMop i, ← id3 s hs i _ (by have := hbox j c; omega),
      ← id3 s hs j _ (by have := hbox i c; omega)]
    congr 1; ring
  have hodd : Odd (finrank ℝ (Dual ℝ ((Fin n → Fin d) → ℝ))) := by
    rw [Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card]
    simpa using hd.pow
  obtain ⟨l, hl0, lam, hl⟩ := exists_common_eigenvector (fun i => (Mop i).dualMap)
    (fun i j l => LinearMap.ext fun c => congrArg l (hcomm j i c)) hodd
  have hl' : ∀ i c, l (red s (X i * boxPoly n d c)) = lam i * l c := fun i c => by
    exact LinearMap.congr_fun (hl i) c
  -- the functional is a multiple of evaluation at `lam`
  have hmon : ∀ (N : ℕ) (α : Fin n →₀ ℕ), (α.sum fun _ e => e) = N → N ≤ D →
      l (red s (monomial α 1)) = eval lam (monomial α (1 : ℝ)) * l (red s 1) := by
    intro N
    induction N with
    | zero =>
      intro α hα _
      have : α = 0 := by
        ext i
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hα
        exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
      subst this
      simp
    | succ N ih =>
      intro α hα hND
      have : ∃ i, α i ≠ 0 := by
        by_contra hno
        push Not at hno
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hα
        simp [hno] at hα
      obtain ⟨i, hi⟩ := this
      set β := α - Finsupp.single i 1 with hβ
      have hαβ : α = Finsupp.single i 1 + β := by
        rw [hβ, add_tsub_cancel_of_le]
        exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hβN : (β.sum fun _ e => e) = N := by
        rw [hαβ, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hα
        omega
      have hm : monomial α (1 : ℝ) = X i * monomial β 1 := by
        rw [X, monomial_mul_monomial, one_mul, ← hαβ]
      have hdeg : (monomial β (1 : ℝ)).totalDegree ≤ N := hβN ▸ totalDegree_monomial_le _ _
      rw [hm, id3 s hs i _ (by omega), hl', ih β hβN (by omega), map_mul, eval_X, mul_assoc]
  have hev : ∀ v : MvPolynomial (Fin n) ℝ, v.totalDegree ≤ D →
      l (red s v) = eval lam v * l (red s 1) := by
    intro v hv
    conv_lhs => rw [v.as_sum]
    conv_rhs => rw [v.as_sum]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    have : monomial α (v.coeff α) = v.coeff α • monomial α (1 : ℝ) := by simp [smul_monomial]
    rw [this, map_smul, map_smul, hmon _ α rfl ((le_totalDegree hα).trans hv), smul_eval,
      smul_eq_mul, mul_assoc]
  have hl1 : l (red s 1) ≠ 0 := by
    intro h0
    refine hl0 (LinearMap.ext fun c => ?_)
    have := hev (boxPoly n d c) ((boxPoly_totalDegree_le c).trans (by omega))
    rw [id1 s hs, h0, mul_zero] at this
    simpa using this
  refine ⟨lam, fun j => ?_⟩
  have hdD : d ≤ D := by
    have : 0 < n := j.pos
    nlinarith
  have := hev (grid d j + C s * h j) (by
    refine (totalDegree_add _ _).trans (max_le ((grid_totalDegree_le d j).trans hdD) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact (hh j).trans hdD)
  rw [id2 s hs, map_zero] at this
  have := (mul_eq_zero.mp this.symm).resolve_right hl1
  simpa [eval_grid] using this

end MinWidthReLU
