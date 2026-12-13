import M154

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

namespace Stack
variable (L:Stack B P Q c)
include L

omit [Fintype I] in
theorem lower_sign (H:S.Spear z i c X P.a p) (hx:S.Zone z i c (embed x))
    (he:n x≤t):guide P Q p x<guide P Q p (X P.a):=by
  rw[guide_at,guide_at,P.block.one]
  exact add_lt_add_of_lt_of_le (H.site x hx) (mul_le_mul_of_nonneg_left he (L.gap H).le)

theorem tie : ∃a,a≠P.a ∧ guide P Q p (X P.a)=guide P Q p (X a):=by
  obtain ⟨a,ha,he⟩:=sum_hit Q p
  have h:n (X a)=t+1:=by
    have r:=congrArg (fun f:L4→+ℤ=>f (X a)) L.row
    change m (X a)=(-n) (X a) at r
    rw[AddMonoidHom.neg_apply] at r
    have :=L.base;omega
  refine ⟨a,by intro e;rw[e,P.block.one] at h;omega,?_⟩
  rw [guide_at,guide_at,P.block.one,h,he];ring

theorem rise_site [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (H:S.Spear z i c X P.a p): ∃x:L4,S.Zone z i c (embed x)∧t<n x∧
      guide P Q p (X P.a) ≤ guide P Q p x:=by
  obtain ⟨a,ne,eq⟩:=L.tie (p:=p)
  obtain ⟨x,hx,ex⟩:=A.level_reach R ne eq.le
  rw[L.low.1] at hx
  exact ⟨x,hx,lt_of_not_ge (fun h=>ex.not_gt (L.lower_sign H hx h)),ex⟩

theorem fall_site [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (H:S.Spear z i c X P.a p): ∃x:L4,S.Zone z i (!c) (embed x)∧
      guide P Q p x < guide P Q p (X P.a):=by
  have h (a:α)(ne:a≠P.a)(eq:n (X a)=t):guide P Q p (X a)<guide P Q p (X P.a):=by
    rw[guide_at,guide_at,eq,P.block.one]
    exact add_lt_add_left (H.rest a ne) _
  have aux (a b:α)(ne:b≠a)(h₁:guide P Q p (X a) < guide P Q p (X P.a))
      (h₂:B a= !c)(h₃:guide P Q p (X b)≤guide P Q p (X a)):
      ∃x:L4,S.Zone z i (!c) (embed x) ∧ guide P Q p x<guide P Q p (X P.a):=by
    obtain ⟨x,hx,e⟩:=A.level_reach R ne (n:=-guide P Q p) (by
      rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply];exact neg_le_neg h₃)
    rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_le_neg_iff] at e
    exact ⟨x,h₂ ▸ hx,e.trans_lt h₁⟩
  rcases le_total (guide P Q p (X P.b)) (guide P Q p (X P.c)) with h'|h'
  · exact aux _ _ P.block.bc (h _ P.block.ac.symm P.block.three) L.low.2.2.1 h'
  exact aux _ _ P.block.bc.symm (h _ P.block.ab.symm P.block.two) L.low.2.1 h'
end Stack

end Oda.Concrete.Smooth

