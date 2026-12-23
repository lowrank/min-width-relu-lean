module

public import Mathlib


public section

/-!
# Common real eigenvectors in odd dimension

A commuting family of endomorphisms of an odd-dimensional real vector space has
a common eigenvector.
-/

namespace MinWidthReLU

open Module Polynomial Filter

/-- A real polynomial of odd degree has a real root. -/
theorem exists_root_of_odd_natDegree {p : ℝ[X]} (hp : Odd p.natDegree) (hm : p.Monic) :
    ∃ x, p.eval x = 0 := by
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp.pos
  have h1 : Tendsto (fun x => p.eval x) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by simp [hm.leadingCoeff])
  set q : ℝ[X] := -(p.comp (-X)) with hq
  have hqd : q.natDegree = p.natDegree := by simp [hq, natDegree_comp]
  have h2 : Tendsto (fun x => q.eval x) atTop atTop := by
    apply q.tendsto_atTop_of_leadingCoeff_nonneg
    · exact natDegree_pos_iff_degree_pos.mp (hqd ▸ hp.pos)
    · simp [hq, leadingCoeff_comp, hm.leadingCoeff, hp.neg_one_pow]
  obtain ⟨a, ha⟩ := (h1.eventually_ge_atTop 0).exists
  obtain ⟨b, hb⟩ := (h2.eventually_ge_atTop 0).exists
  have hb' : p.eval (-b) ≤ 0 := by simpa [hq] using hb
  have := isPreconnected_univ.intermediate_value (Set.mem_univ (-b)) (Set.mem_univ a)
    p.continuous.continuousOn
  obtain ⟨x, -, hx⟩ := this ⟨hb', ha⟩
  exact ⟨x, hx⟩

theorem exists_common_eigenvector_aux (N : ℕ) : ∀ {ι : Type*} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (M : ι → V →ₗ[ℝ] V)
    (_ : ∀ i j v, M i (M j v) = M j (M i v)) (_ : Odd (finrank ℝ V)) (_ : finrank ℝ V ≤ N),
    ∃ v : V, v ≠ 0 ∧ ∃ lam : ι → ℝ, ∀ i, M i v = lam i • v := by
  induction N with
  | zero => intro ι V _ _ _ M _ ho hN; exact absurd ho.pos (by omega)
  | succ N ih =>
    intro ι V _ _ _ M hc ho hN
    by_cases hs : ∀ i, ∃ c : ℝ, ∀ v, M i v = c • v
    · choose lam hlam using hs
      have : Nontrivial V := finrank_pos_iff.mp ho.pos
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, lam, fun i => hlam i v⟩
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      obtain ⟨c, hc0⟩ := exists_root_of_odd_natDegree (p := (M i).charpoly)
        (by rwa [LinearMap.charpoly_natDegree]) (M i).charpoly_monic
      have hev : Module.End.HasEigenvalue (M i) c :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hc0
      obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
      set S : V →ₗ[ℝ] V := M i - c • LinearMap.id with hS
      have hSv : ∀ v, S v = M i v - c • v := fun v => by simp [hS]
      have hSc : ∀ j v, M j (S v) = S (M j v) := fun j v => by simp [hSv, hc j i]
      have hsum := S.finrank_range_add_finrank_ker
      have hker : 0 < finrank ℝ (LinearMap.ker S) := by
        have : Nontrivial (LinearMap.ker S) :=
          ⟨⟨w, by simp [LinearMap.mem_ker, hSv, hw.apply_eq_smul]⟩, 0,
            fun h => hw.2 (congrArg Subtype.val h)⟩
        exact finrank_pos
      have hran : 0 < finrank ℝ (LinearMap.range S) := by
        obtain ⟨v, hv⟩ := hi c
        have : Nontrivial (LinearMap.range S) :=
          ⟨⟨S v, v, rfl⟩, 0, fun h => hv (sub_eq_zero.mp ((hSv v).symm.trans
            (congrArg Subtype.val h)))⟩
        exact finrank_pos
      have key : ∀ W : Submodule ℝ V, (∀ j, ∀ v ∈ W, M j v ∈ W) → Odd (finrank ℝ W) →
          finrank ℝ W ≤ N → ∃ v : V, v ≠ 0 ∧ ∃ lam : ι → ℝ, ∀ i, M i v = lam i • v := by
        intro W hW hoW hNW
        obtain ⟨v, hv, lam, hl⟩ := ih (fun j => (M j).restrict (hW j))
          (fun a b v => Subtype.ext (hc a b v)) hoW hNW
        exact ⟨v, fun h => hv (Subtype.ext h), lam, fun j => congrArg Subtype.val (hl j)⟩
      rcases Nat.even_or_odd (finrank ℝ (LinearMap.ker S)) with he | hod
      · refine key (LinearMap.range S) ?_ ?_ (by omega)
        · rintro j _ ⟨v, rfl⟩; exact ⟨M j v, (hSc j v).symm⟩
        · rw [← hsum] at ho; exact (Nat.odd_add.mp ho).mpr he
      · refine key (LinearMap.ker S) ?_ hod (by omega)
        intro j v hv
        rw [LinearMap.mem_ker] at hv ⊢
        rw [← hSc, hv, map_zero]

/-- Commuting endomorphisms in odd real dimension have a common eigenvector. -/
theorem exists_common_eigenvector {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (M : ι → V →ₗ[ℝ] V) (hc : ∀ i j v, M i (M j v) = M j (M i v))
    (ho : Odd (finrank ℝ V)) :
    ∃ v : V, v ≠ 0 ∧ ∃ lam : ι → ℝ, ∀ i, M i v = lam i • v :=
  exists_common_eigenvector_aux _ M hc ho le_rfl

end MinWidthReLU
