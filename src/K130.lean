import K129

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
variable (T:S.Triangle v y₁ y₂ i j g h k 1 c 1)
include T
theorem fourth (U:S.TriCap i j g k h l a b) (ha:2≤a)
    (P:S.Pos i j h k 2 1 0 t) (ht:4≤t) : S.Pos i j h k 1 2 0 4 := by
  obtain ⟨u,N,_⟩ := U.north
  obtain ⟨w,E,_⟩ := U.east
  have M:S.Board y₂ k i g h := T.north.switch.swap.diagonal
  have B:S.Board y₁ k j g h := T.east.swap.diagonal
  have Q:S.Quad y₂ u y₁ w k i g h j l 1 1 1 :=
    ⟨M,N.switch,B,E.switch,zero_lt_one,fun x hg hh=>by rw [U.wall,hh,hg];ring,
      fun x hg hh=>by rw [T.plane,hh,mul_zero] at hg;omega⟩
  obtain ⟨x,hi,hj,hh,hk⟩ := T.base.site 1 2 0 4
  have hg : S.sl g x=2 := by rw [T.plane,hi,hj,hh,hk];ring
  have hl : 0<S.sl l x := by rw [U.wall,hg,hh,hk,mul_zero];omega
  obtain ⟨y,hy,yi,yj,yh,yk⟩ := P
  have yg : 2≤S.sl g y := by rw [T.plane,yi,yj,yh,yk,mul_zero];omega
  refine ⟨x,M.roll.high_strict hg hh ?_ hy yg yh,hi,hj,hh,hk⟩
  intro e he
  rcases Q.brim he with rfl|rfl|rfl|rfl <;> omega
end Triangle

end Oda.Concrete.Smooth

