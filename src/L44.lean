import L43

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
variable (T:S.Triangle v y₁ y₂ h k g i j 1 c d')
include T

theorem packed (p:R4) :
    S.pack p h + S.pack p k + S.pack p g =
      2+(c:ℝ)*S.pack p i+(d':ℝ)*S.pack p j :=by
  have lev:S.level g v=1:=by
    change S.sl g v=1
    rw [T.plane,show S.sl h v=0 from T.base.i0,show S.sl k v=0 from T.base.j0,
      show S.sl i v=0 from T.base.h0,show S.sl j v=0 from T.base.k0];ring
  have aux (a b m n) (A:S.Pos h k i j a b m n) :
      S.speed v (S.row g) h*a+S.speed v (S.row g) k*b+
      S.speed v (S.row g) i*m+S.speed v (S.row g) j*n= -a-b+c*m+d'*n:=by
    obtain ⟨x,_,rfl,rfl,rfl,rfl⟩:=A
    have he:=T.base.row_sl g x
    rw [T.plane,lev] at he;linarith only [he]
  have ah:=aux _ _ _ _ T.base.unit
  have ak:=aux _ _ _ _ T.base.switch.unit.switch
  have ai:=aux _ _ _ _ T.base.roll.unit.roll_back
  have aj:=aux _ _ _ _ T.base.roll.switch.unit.switch.roll_back
  rw [T.base.slack_four g, lev,show S.speed v (S.row g) h= -1 by linarith only [ah],
    show S.speed v (S.row g) k= -1 by linarith only [ak],
    show S.speed v (S.row g) i= c by linarith only [ai],
    show S.speed v (S.row g) j= d' by linarith only [aj]]
  push_cast;ring

end Triangle

end Oda.Concrete.Smooth

