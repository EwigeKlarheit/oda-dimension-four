import K142

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r a b c d')
include B
theorem old_y (hz:S.Near z i j) (A:S.Tight z j i h m x) (hh:S.sl h x=0) :
    S.Stroll j i h k x := by
  by_cases hr₀:r=0
  · exact (B.reverse hr₀).old_x hz.switch A hh
  have hr:1≤r:=by have := B.rate;omega
  have hp:=(A.on_grid hh k).switch
  obtain ⟨h₁,h₂⟩ := B.lower hp
  rw [mul_zero] at h₁
  rw [mul_zero] at h₂
  have hb:=pos_of_mul_pos_left (show 0<b*S.sl k x by omega) hp.nn.2.2.2
  have hd:=pos_of_mul_pos_left (show 0<d'*S.sl k x by omega) hp.nn.2.2.2
  have hm := le_antisymm (A.low_y (B.swap.unit_x hb.le hd).swap.switch) A.min_pos
  subst m
  obtain ⟨u,y,Q,P,hu⟩ := B.base.switch.reach_min A
  have hy : 2≤y := by have := B.axis_bound Q.switch;omega
  by_cases hg:r≤d'
  · have hk:=(A.fixed (B.swap.good_y hr hb hg).swap.switch hh.ge).2
    have U := B.at_two (t:=2) (s:=1) (by decide) (by decide) (by omega)
      (by rw [show (1:ℤ)-2= -1 by decide,mul_neg_one];omega) P.switch hy
    have := (A.fixed U.switch hh.ge).2
    omega
  obtain ⟨hb',hd'⟩:=B.swap.deficient hr hb (by omega)
  have hr' : 2≤r := by omega
  have hk:=(A.fixed (B.swap.bad_y hr' hb' hd').swap.switch hh.ge).2
  subst b
  have := (A.fixed (B.twisted hr' hd' P.switch hy).switch hh.ge).2
  omega
end Bend

end Oda.Concrete.Smooth

