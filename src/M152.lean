import M151

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

structure Stack (B:α→Bool) {X:α→L4} {n m:L4→+ℤ} {t s:ℤ}
    (P:Pane X n t) (Q:Pane X m s) (c:Bool):Prop where
  D:Double X n t
  row:m= -n
  base:s= -(t+1)
  low:P.Single B c
  high:Q.Single B (!c)

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
namespace Stack
variable (L:Stack B P Q c)
include L

theorem mirror:Stack B Q P (!c):=by
  obtain ⟨D,rfl,rfl,h₁,h₂⟩:=L
  exact ⟨D.flip,(neg_neg _).symm,by omega,h₂,by rw[Bool.not_not];exact h₁⟩

theorem height : n (X Q.a)=t+1:=by
  obtain ⟨_,rfl,rfl,_,_⟩:=L
  have h:=Q.block.one;rw[AddMonoidHom.neg_apply,neg_inj] at h;exact h

theorem horiz : n Q.e=0 ∧ n Q.f=0:=by
  have ha:=L.height
  obtain ⟨_,rfl,rfl,_,_⟩:=L
  have h:=Q.block.two;have k:=Q.block.three
  rw[AddMonoidHom.neg_apply,neg_inj] at h k
  rw [Pane.e,Pane.f,map_sub,map_sub,h,k,ha];omega

theorem round [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    {k:ℤ} (hk:0<k) (hx:S.Zone z i c (embed x)) (he:n x=t+k) :
    ∃r s u w:ℤ, Rounded P x (X Q.a+u • Q.e+w • Q.f) k r s ∧ u≤0 ∧ w≤0:=by
  obtain ⟨D,rfl,rfl,_,hq⟩:=L
  obtain ⟨r,s,u,w,h₁,h₂⟩:=A.colored (A.card R) P D Q hk hx he
  refine ⟨r,s,u,w,h₁,?_⟩
  obtain ⟨_,hb,hc,hd⟩:=hq
  rw [Bool.not_not] at hb hc hd
  unfold Pane.atBit at h₂
  split at h₂ <;> split at h₂ <;> first | omega | contradiction

end Stack

end Oda.Concrete.Smooth

