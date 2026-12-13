import L51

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

omit [Fintype I] in
theorem mark : S.level g v=1:=by
  change S.sl g v=1
  rw [T.plane,show S.sl i v=0 from T.base.i0,show S.sl k v=0 from T.base.j0,
    show S.sl h v=0 from T.base.h0,show S.sl j v=0 from T.base.k0]
  ring

omit [Fintype I] in
theorem pivot : S.Triangle y₂ y₁ v i g k h j 1 c d':=
  ⟨T.north,T.east.switch,T.base,T.on_i,T.mark,fun x=>by rw [T.plane];ring⟩

omit [Fintype I] in
theorem frame : S.Board v i j h k := T.base.rotate.rotate.swap

theorem elbow : S.Pos i j h k (1+c) 0 1 0:=by
  obtain ⟨x,hx,hk,hi,hh,hj⟩:=T.switch.north_unit
  exact ⟨x,hx,hi,hj,hh,hk⟩

theorem end_bar (hc:0≤c) : S.Pos i j h k 1 0 1 c:=by
  obtain ⟨x,hx,hi,hk,hh,hj⟩:=T.one_cost (t:=1) (s:=c) (by omega) hc (by omega)
  exact ⟨x,hx,hi,hj,hh,hk⟩

theorem across (hd:0≤d') : S.Pos i j h k 1 1 0 d' :=by
  obtain ⟨x,hx,hi,hk,hj,hh⟩:=T.swap.one_cost (t:=1) (s:=d') (by omega) hd (by omega)
  exact ⟨x,hx,hi,hj,hh,hk⟩

theorem bridge (hd:0≤d') : S.Pos i j h k 1 1 0 0:=by
  obtain ⟨x,hx,hi,hk,hj,hh⟩:=T.swap.one_cost (t:=1) (s:=0) (by omega) (by omega) (by omega)
  exact ⟨x,hx,hi,hj,hh,hk⟩

end Triangle

end Oda.Concrete.Smooth

