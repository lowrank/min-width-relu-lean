module

public import Mathlib

@[expose] public section

namespace MinWidthReLU

/-- The integral lift test for the orientation character on the zero manifold.
Here the finitely generated abelian group is its integral first homology. -/
theorem integral_lift_iff_kills_torsion {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (χ : A →+ ZMod 2) :
    (∃ u : A →+ ℤ, ∀ a, (u a : ZMod 2) = χ a) ↔
      Submodule.torsion ℤ A ≤ LinearMap.ker χ.toIntLinearMap := by
  let T := Submodule.torsion ℤ A
  constructor
  · rintro ⟨u, hu⟩ a ha
    obtain ⟨z, hz⟩ := (Submodule.mem_torsion_iff a).mp ha
    have hzu := congrArg u hz
    change u ((z : ℤ) • a) = u 0 at hzu
    rw [map_zsmul, map_zero, zsmul_eq_mul] at hzu
    have hzero : u a = 0 := (mul_eq_zero.mp hzu).resolve_left (nonZeroDivisors.ne_zero z.property)
    change χ a = 0
    rw [← hu, hzero, Int.cast_zero]
  · intro h
    let χ' := T.liftQ χ.toIntLinearMap h
    let red := (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
    obtain ⟨v, hv⟩ := Module.projective_lifting_property red χ' ZMod.intCast_surjective
    refine ⟨(v.comp T.mkQ).toAddMonoidHom, fun a => ?_⟩
    exact LinearMap.congr_fun hv (T.mkQ a)

/-- The order-four obstruction that can remain after lifting modulo four.
The two entries model the base circle and a torsion generator in first homology. -/
theorem mod_four_lift_without_integral_lift :
    ∃ (χ : ℤ × ZMod 4 →+ ZMod 2) (v : ℤ × ZMod 4 →+ ZMod 4),
      (∀ a, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (v a) = χ a) ∧
      ¬ ∃ u : ℤ × ZMod 4 →+ ℤ, ∀ a, (u a : ZMod 2) = χ a := by
  let red := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let v := AddMonoidHom.snd ℤ (ZMod 4)
  refine ⟨red.comp v, v, fun _ => rfl, ?_⟩
  rintro ⟨u, hu⟩
  let a : ℤ × ZMod 4 := (0, 1)
  have ha : (4:ℕ) • a = 0 := by decide
  have h := congrArg u ha
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h
  have hz : u a = 0 := by omega
  have hone : (red.comp v) a = 1 := map_one (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  have := hu a
  rw [hz, Int.cast_zero, hone] at this
  exact zero_ne_one this

end MinWidthReLU
