import M235

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}

def verge (n q:L4→+ℤ) (a c:ℤ):L4→+ℤ:= (2:ℤ) • q-minTilt a c • n
theorem verge_at (x:L4):verge n q a c x=2*q x-minTilt a c*n x:=by simp [verge]

namespace Road
variable (L:S.Road i B P Q ξ p q u w a b c d)
include L
omit [Fintype I]

theorem loud : S.Loud i (asTone (verge n q a c)):=
  ⟨P.f,L.bot.rf,by simp[asTone_at,verge_at,L.bot.wf,L.bot.nf]⟩

theorem blue (A:S.Team z i B N T X) (hd:d≠0)
    (hx:S.Zone z i ξ (embed x)) (he:n x≤t):
    verge n q a c x≤verge n q a c (X P.a)+1:=by
  rw[verge_at,verge_at,P.block.one]
  linarith only [L.y_low A hd hx he,(lip_bounds a c).2,
    mul_le_mul_of_nonpos_right (tilt_le a c) (sub_nonpos.mpr he)]

theorem red (A:S.Team z i B N T X) (hd:d≠0)
    (hx:S.Zone z i (!ξ) (embed x)) (he:n x≤t):
    verge n q a c (X P.a)+1≤verge n q a c x:=by
  rw[verge_at,verge_at,P.block.one]
  linarith only [L.y_high A hd hx he,(lip_bounds a c).2]

end Road

end Oda.Concrete.Smooth

