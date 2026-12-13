import L40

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

theorem rising (R:S.Outside z i) : 0≤d':=by
  obtain ⟨x,hx,hj,hi⟩:=(T.base.roll.belt R.one R.nonneg R.miss).1
  have hh:=(S.sl_iff _).mp hx
  have he:=hh g
  rw [T.plane,hi _ rfl,mul_zero] at he
  by_contra! hn
  linarith only [he,hh h,hh k,hj,mul_le_mul_of_nonneg_right (show d'≤-1 by omega) (hh j)]

theorem same_slope (hd:d'=0) (N:S.Board w i l h k) :
    ∃u w':V, ∃b, S.Triangle w u w' h k g i l 1 c b:=by
  have hl:g≠l:=by
    rintro rfl
    have he:=T.plane w
    rw [hd,zero_mul,show S.sl h w=0 from N.h0,show S.sl k w=0 from N.k0,
      show S.sl i w=0 from N.i0,show S.sl g w=0 from N.j0,mul_zero] at he
    omega
  obtain ⟨u,a,b,o,p,E⟩:=N.roll.triangle_of_missing (by
    rintro ⟨x,hx,xh,xk,xi,_⟩
    have he:=(S.sl_iff _).mp hx g
    rw [T.plane,hd,zero_mul,xi,mul_zero,xh,xk] at he
    omega)
  have hg:S.level g o=0:=by
    change S.sl g o=0
    rw [T.plane,hd,zero_mul,show S.sl h o=1 from E.on_i,
      show S.sl k o=0 from E.east.j0,show S.sl i o=0 from E.east.h0,mul_zero];ring
  have eq:g=u:=(E.east.all_rows hg).resolve_right (by
    rintro (h₁|h₁|h₁)
    · exact T.east.ij h₁
    · exact T.east.ih h₁
    exact hl h₁)
  subst u
  obtain ⟨x,_,xi,xl,xh,xk⟩:=N.unit
  have hh:=T.plane x;have he:=E.plane x
  rw [hd,zero_mul,xi,mul_one] at hh
  rw [xl,mul_zero,xi,mul_one] at he
  have ha:a=c:=by omega
  rw [ha] at E;exact ⟨o,p,b,E⟩

end Triangle

end Oda.Concrete.Smooth

