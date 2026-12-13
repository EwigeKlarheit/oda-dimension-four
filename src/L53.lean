import L52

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

theorem bundle {p:R4} (R:S.InnerRim i j p):
    1≤S.pack p h ∧ 1≤S.pack p k ∧ 1≤S.pack p g ∧
      S.pack p k+S.pack p g=1+c*S.pack p h+d':=by
  refine ⟨R.inside _ T.frame.rotate.flank,R.inside _ T.base.flank,R.inside _ T.north.flank,?_⟩
  have he:=T.packed p
  rw [R.sum,R.tight] at he
  linarith only [he]

theorem shifted (hc:c= -1) :
    ∃u w:V,S.Triangle v u w i h g k j 1 (-1) d':=by
  obtain ⟨m,a,b,x,y,N⟩:=T.base.rotate.swap.triangle_of_missing (by
    rintro ⟨x,hx,hi,hh,hk,hj⟩
    have he:=(S.sl_iff _).mp hx g
    rw [T.plane,hi,hk,hh,hj,hc,mul_zero] at he;omega)
  have hg:S.level g x=0:=by
    change S.sl g x=0
    rw [T.plane,show S.sl i x=1 from N.on_i,show S.sl h x=0 from N.east.j0,
      show S.sl k x=0 from N.east.h0,show S.sl j x=0 from N.east.k0];ring
  have eq:g=m:=(N.east.all_rows hg).resolve_right (by
    rintro (he|he|he)
    · exact T.east.ih he
    · exact T.east.ij he
    exact T.east.ik he)
  subst m
  obtain ⟨x₀,_,hi,hk,hh,hj⟩:=T.base.switch.unit.switch
  have he:=T.plane x₀;have hf:=N.plane x₀
  rw [hi,hk,hh,hj,mul_zero,mul_zero] at he
  rw [hi,hk,hh,hj,mul_one,mul_zero] at hf
  have ha:a= -1:=by omega
  obtain ⟨x₁,_,hi,hj,hh,hk⟩:=T.frame.switch.unit.switch
  have he:=T.plane x₁;have hf:=N.plane x₁
  rw [hi,hk,hh,hj,mul_zero,mul_one] at he
  rw [hi,hk,hh,hj,mul_zero,mul_one] at hf
  have hb:b=d':=by omega
  subst a b;exact ⟨_,_,N⟩

end Triangle

end Oda.Concrete.Smooth

