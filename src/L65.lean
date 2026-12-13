import L64

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i k g h j 1 c d')
include T

theorem third_drop (hc:0<c) (hd:d'= -1): S.Pos i j h k 1 1 1 0:=by
  obtain ⟨x,y,U⟩:=T.east.rotate.rotate.swap.recover_triangle (c:=c) (d':=-1) (g:=i) (by
    intro x;rw [T.plane,hd];ring)
  obtain ⟨p,hp,hg,hj,hh,hk⟩:=U.one_cost (t:=c-1) (s:=1) (by omega) (by omega) (by omega)
  have he:=T.plane p
  rw [hg,hj,hh,hk,hd,mul_one] at he
  exact ⟨p,hp,by omega,hj,hh,hk⟩

omit [Fintype I] in
theorem reverse_end (Y:S.Pos i j h g 1 1 n 0) :
    S.Pos i j h k 1 1 n (d'+c*n):=by
  obtain ⟨x,hx,xi,xj,xh,xg⟩:=Y
  have he:=T.plane x
  rw [xi,xj,xh,xg,mul_one] at he
  exact ⟨_,hx,xi,xj,xh,by omega⟩

theorem low_edge (hc:0<c) (hn:1≤n) (Y:S.Pos i j h k 1 1 n 0) :
    S.Pos i j h k 1 1 1 0:=by
  have :=T.swap.gain
  by_cases hd:0≤d'
  · exact T.frame.along_h (T.bridge hd) Y (by omega) hn
  exact T.third_drop hc (by omega)

end Triangle

end Oda.Concrete.Smooth

