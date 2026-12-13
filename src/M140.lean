import M139

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

omit [Fintype I] in
theorem Zone.bot_equiv : S.Zone z i false (embed x) ↔ x∈S.deck i 0:=by
  change _ ↔ Site V 1 x ∧ S.sl i x=0
  rw[one_site,Zone,S.val_int,Int.cast_eq_zero]
  exact and_comm

omit [Fintype I] in
theorem Zone.top_equiv (hi:S.D z i=1) : S.Zone z i true (embed x) ↔ z-x∈S.deck i 1:=by
  change _ ↔ Site V 1 (z-x) ∧ S.sl i (z-x)=1
  rw[one_site,Zone,S.val_int,Int.cast_eq_zero,S.sl_sub,hi]
  change _ ↔ embed (z-x)∈hull V ∧ _
  rw[map_sub,sub_eq_self]
  exact and_comm

namespace Team
variable [Fintype α] (W:S.Team z i B N T X) (R:S.Outside z i)
include W R

theorem level_bot (D:Double X n t) (c:Bool):
    ∃x:L4,S.Zone z i c (embed x)∧n x≤t:=by
  obtain ⟨P⟩:=W.pane (W.card R) D
  obtain ⟨a,ha,hc⟩:=W.varied R D P (!c)
  have h : B a=c:=by cases e:B a <;> cases c <;> simp_all
  obtain ⟨b,hb,ne⟩ : ∃b,n (X b)=t ∧ b≠a:=by
    by_cases e:P.a=a
    · exact ⟨P.b,P.block.two,e ▸ P.block.ab.symm⟩
    exact ⟨P.a,P.block.one,e⟩
  obtain ⟨x,hx,hh⟩:=W.level_reach R ne
    (n:=-n) (by rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,ha,hb])
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,ha] at hh
  exact ⟨x,h ▸ hx,by omega⟩

theorem level_top (D:Double X n t) (c:Bool):
    ∃x:L4,S.Zone z i c (embed x)∧t<n x:=by
  obtain ⟨x,hx,hh⟩:=W.level_bot R D.flip c
  rw[AddMonoidHom.neg_apply] at hh
  exact ⟨x,hx,by omega⟩
end Team

end Oda.Concrete.Smooth

