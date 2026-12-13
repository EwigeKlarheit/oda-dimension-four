import M282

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

theorem Curb.unsplit [Fintype α] (E:Curb B P Q false) (A:S.Eight z i B N T X)
    (R:S.Outside z i):False:=by
  obtain ⟨P,Q,p,q,u,w,a,b,c,d,L⟩:=E.road A R
  obtain ⟨rfl,rfl⟩:=L.special A.toTeam R rfl
  have h:=L.det
  have e:d=0:=(mul_eq_zero.mp (show a*d=0 by linarith only [h])).resolve_left L.pos.ne'
  subst d
  exact L.cell A.toTeam R

theorem Eight.no_curb [Fintype α] (A:S.Eight z i B N T X)
    (R:S.Outside z i):¬Curb B P Q ξ:=by
  intro E
  cases ξ
  · exact E.unsplit A R
  exact E.mirror.unsplit A R

end Oda.Concrete.Smooth

