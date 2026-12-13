import K139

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
variable (B:S.Bend v w i j h k g l r a 0 c d')
include B
theorem old_axis (hz:S.Near z i j) (A:S.Tight z i j h m x) (hh:S.sl h x=0)
    (hk:S.sl k x=1) (hd:1≤d') : S.Stroll i j h k x := by
  have ha := B.inner_lid.positive hz.high
  have hc : -1≤c := by have := B.coeff;have := mul_nonneg B.rate ha.le;omega
  by_cases he:1≤c
  · apply A.exposed hh hk (B.unit_x ha.le he)
    intro p q P
    have := (B.lower P).2
    rw [sub_self,mul_zero] at this
    have hp:=P.nn.2.2.1;have hq:=P.nn.2.2.2
    by_contra! hn
    rw [show p=0 by omega,show q=0 by omega,mul_zero,mul_zero] at this
    omega
  by_cases he':1≤c+d'
  · apply A.exposed hh hk (B.interior_step hz A hh hk hd (t:=1) (by decide) (by decide) (by omega))
    intro p q P
    have := (B.lower P).2
    rw [sub_self,mul_zero] at this
    have := mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) P.nn.2.2.1
    have := pos_of_mul_pos_right (show 0<d'*q by omega) (show 0≤d' by omega)
    omega
  have cx : c= -1 := by omega
  have dx : d'=1 := by omega
  apply A.exposed hh hk (B.interior_step hz A hh hk hd (t:=2) (by decide) (by decide) (by omega))
  intro p q P
  have := (B.lower P).2
  rw [sub_self,mul_zero,cx,dx] at this;omega
end Bend

end Oda.Concrete.Smooth

