import M74

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem varied (D:Double X n t) (P:Pane X n t) (c:Bool):
    ∃a,n (X a)=t ∧ B a≠c:=by
  by_cases e:B P.a=c
  · obtain ⟨Q⟩:=A.pane (A.card R) D.flip
    obtain ⟨x,hx,hh⟩:=A.level_reach R P.block.ab.symm
      (n:=-n) (by rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,P.block.one,P.block.two])
    rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,P.block.one] at hh
    have he:- (-(t+1)+1)=t:=by omega
    have ha :- -n=n:=neg_neg _
    have PP:Pane X (- -n) (- (-(t+1)+1)):=by rwa[he,ha]
    obtain ⟨_,_,u,w,_,h⟩:=A.colored (A.card R) Q D.flip PP
      (m:=t-n x+1) (by omega) hx (by rw [AddMonoidHom.neg_apply];omega)
    have eq:=PP.on u w
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_neg] at eq
    exact ⟨_,eq.trans he,by rw[←e];exact h⟩
  exact ⟨P.a,P.block.one,e⟩

end Team

end Oda.Concrete.Smooth

