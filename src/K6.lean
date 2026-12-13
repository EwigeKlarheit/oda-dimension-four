import K5

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T : S.Triangle v y₁ y₂ i j g h k n c d')
include T

omit [Fintype I] in
theorem switch : S.Triangle v y₂ y₁ j i g h k n c d' :=
  ⟨T.base.switch,T.north.switch,T.east.switch,T.on_j,T.on_i,fun x => by rw [T.plane];ring⟩

omit [Fintype I] in
theorem swap : S.Triangle v y₁ y₂ i j g k h n d' c :=
  ⟨T.base.swap,T.east.swap,T.north.swap,T.on_i,T.on_j,fun x => by rw [T.plane];ring⟩

omit [Fintype I] in
theorem depth (z : L4) : S.D z g=2*n-S.D z i-S.D z j+c*S.D z h+d'*S.D z k := by
  have he := T.plane (z-0)
  simp only [sl_sub] at he
  linear_combination he + T.plane 0

omit [Fintype I] in
theorem bound (hp : S.Pos i j h k t s a b) : 0 ≤ n-t-s+c*a+d'*b := by
  obtain ⟨x,hx,rfl,rfl,rfl,rfl⟩ := hp
  rw [← T.plane];exact (S.sl_iff _).mp hx _

theorem north_unit : S.Pos i j h k 0 (n+c) 1 0 := by
  obtain ⟨x,hx,hh,hg,hi,hk⟩ := T.north.diagonal.unit
  rw [T.plane,hi,hh,hk,mul_one,mul_zero] at hg
  exact ⟨x,hx,hi,by omega,hh,hk⟩

theorem gain : -n ≤ c := by have := T.north_unit.nn;omega

theorem one_cost (ht : 0≤t) (hs : 0≤s) (he : t+s ≤ n+c) : S.Pos i j h k t s 1 0 := by
  have hp : S.Pos i j h k 0 0 1 0 := T.base.diagonal.unit.diagonal
  exact T.base.on_sum ht hs rfl (T.base.along_i hp T.switch.north_unit.switch (by omega) he)
    (T.base.along_j hp T.north_unit (by omega) he)

end Triangle

end Oda.Concrete.Smooth

