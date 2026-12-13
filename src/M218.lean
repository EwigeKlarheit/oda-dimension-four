import M217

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

def Pane.Duo (P:Pane X n t) (B:α→Bool) (ξ:Bool):Prop:=
  B P.a= !ξ ∧ B P.b= !ξ ∧ B P.c=ξ ∧ B P.d=ξ

theorem Pane.Duo.step (h:P.Duo B ξ):P.stepB.Duo B ξ:=⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem Pane.step_e (P:Pane X n t):P.stepB.e= -P.e:=(neg_sub _ _).symm
theorem Pane.step_f (P:Pane X n t):P.stepB.f=P.f:=by
  change X P.d-X P.b=P.f
  rw[P.d_eq,Pane.e];abel

structure Curb (B:α→Bool) {X:α→L4} {n m:L4→+ℤ} {t s:ℤ}
    (P:Pane X n t) (Q:Pane X m s) (ξ:Bool):Prop where
  D:Double X n t
  row:m= -n
  base:s= -(t+1)
  low:P.Duo B ξ
  high:Q.Duo B (!ξ)

namespace Curb
variable (L:Curb B P Q ξ)
include L

theorem mirror:Curb B Q P (!ξ):=by
  obtain ⟨D,rfl,rfl,h₁,h₂⟩:=L
  exact ⟨D.flip,(neg_neg _).symm,by omega,h₂,by rw[Bool.not_not];exact h₁⟩

theorem first:Curb B P.stepB Q ξ:=⟨L.D,L.row,L.base,L.low.step,L.high⟩

theorem second:Curb B P Q.stepB ξ:=⟨L.D,L.row,L.base,L.low,L.high.step⟩

theorem height : n (X Q.a)=t+1:=by
  obtain ⟨_,rfl,rfl,_,_⟩:=L
  have h:=Q.block.one;rw[AddMonoidHom.neg_apply,neg_inj] at h;exact h

theorem horiz : n Q.e=0 ∧ n Q.f=0:=by
  have ha:=L.height
  obtain ⟨_,rfl,rfl,_,_⟩:=L
  have h:=Q.block.two;have k:=Q.block.three
  rw[AddMonoidHom.neg_apply,neg_inj] at h k
  rw [Pane.e,Pane.f,map_sub,map_sub,h,k,ha];omega

end Curb

structure Lines (S:Smooth V I) (i:I) {α:Type*} (B:α→Bool) {X:α→L4} {n m:L4→+ℤ} {t s:ℤ}
    (P:Pane X n t) (Q:Pane X m s) (ξ:Bool) (p q u w:L4→+ℤ):Prop where
  L:Curb B P Q ξ
  bot:S.Triad i n P.e P.f (X Q.a-X P.a) u q
  top:S.Triad i m Q.e Q.f (X P.a-X Q.a) w p

end Oda.Concrete.Smooth

