import M15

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
theorem strict_fit (F:S.Fit i N T a x) (hx:x≠X a):N a (X a)<N a x:=by
  rw [(A.hit a).eq]
  exact (A.bars.lower F).lt_of_ne (fun e=>hx (A.only (A.card R)
    (show S.Contact i N T a x from ⟨F,e.symm⟩)))

theorem transit (H:S.Legal z i (B a) n (n (X a)))
    (F:S.Fit i N T a x) : n (X a)≤n x:=by
  classical
  by_contra! h
  let C:={y:L4|S.Fit i N T a y ∧ y≠X a}
  have hc:C.Finite:=(A.finite_fit R a).subset (fun _ hy=>hy.1)
  obtain ⟨k,m,hk,hm,hw,y,hy,he⟩:=weight_cross hc (fun y=>N a y-N a (X a)) (fun y=>n y-n (X a))
    (fun y hy=>sub_pos.mpr (A.strict_fit R hy.1 hy.2))
    ⟨x,⟨F,fun e=>h.ne (congrArg n e)⟩,sub_nonpos.mpr h.le⟩
  let r:=k • N a+m • n
  have hr:S.Legal z i (B a) r (r (X a)):=(A.clean a).pivot H hk hm
  have eq(q:L4):r q-r (X a)=k*(N a q-N a (X a))+m*(n q-n (X a)):=by
    simp [r];ring
  have D:=A.toSeal.replace hr (by
    intro q hq
    by_cases e:q=X a
    · exact (congrArg r e).ge
    exact sub_nonneg.mp ((eq q).symm ▸ hw q ⟨hq,e⟩))
  have K:=hy.1.replace r
  rw [show r y=r (X a) from sub_eq_zero.mp ((eq y).trans he)] at K
  exact hy.2 (D.unique R (A.card R) K ((A.hit a).fit.replace r))

end Team

end Oda.Concrete.Smooth

