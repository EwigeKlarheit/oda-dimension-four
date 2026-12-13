import M156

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

theorem pick [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i):
    ∃p q:L4→+ℤ,S.Spear z i c X P.a p ∧ S.Spear z i (!c) X Q.a q ∧
      p P.e*q P.f≠p P.f*q P.e:=by
  let p:=N P.a
  let q:=N Q.a
  have h₁:S.Spear z i c X P.a p:=A.spear L.low.1
  have h₂:S.Spear z i (!c) X Q.a q:=A.spear L.high.1
  by_cases h:p P.e*q P.f=p P.f*q P.e
  · obtain ⟨u,w,D⟩:=A.basis (A.card R) P L.height
    obtain ⟨k,hk⟩:=h₂.boost R.one u
    refine ⟨p,_,h₁,hk,?_⟩
    simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,D.ue,D.uf,zsmul_eq_mul,Int.cast_id]
    intro e
    linarith only [e,h₁.negative.2,congrArg (k*·) h]
  exact ⟨p,q,h₁,h₂,h⟩

theorem horizontal (a:α) (h:n (X a)=t) : m (X a)=s+1:=by
  have er:=congrArg (fun r:L4→+ℤ=>r (X a)) L.row
  change m (X a)=(-n) (X a) at er
  rw[AddMonoidHom.neg_apply] at er
  have :=L.base;omega

omit [Fintype I] in
theorem free (A:S.Team z i B N T X) (h:p P.e*q P.f≠p P.f*q P.e):
    S.FreeTone i (asTone n) (asTone (guide P Q p)) (-asTone (guide Q P q)):=by
  rintro ⟨a,b,he⟩
  have aux(d:L4)(hd:S.row i d=0)(h₁:n d=0)(h₂:m d=0):-(q d:ℝ)=b*(p d:ℝ):=by
    have hh:=he d hd
    simp only [AddMonoidHom.neg_apply,asTone_at,guide_at,h₁,h₂,mul_zero,add_zero,
      Int.cast_zero,zero_add] at hh
    exact hh
  have e₁:=aux P.e (A.row_diff P.b P.a) (by rw[Pane.e,map_sub,P.block.two,P.block.one,sub_self]) L.mirror.horiz.1
  have e₂:=aux P.f (A.row_diff P.c P.a) (by rw[Pane.f,map_sub,P.block.three,P.block.one,sub_self]) L.mirror.horiz.2
  apply h
  have he : (p P.e:ℝ)*(q P.f:ℝ)=(p P.f:ℝ)*(q P.e:ℝ):=by
    linarith only [congrArg ((p P.e:ℝ)*·) e₂,congrArg ((p P.f:ℝ)*·) e₁]
  exact_mod_cast he
end Stack

end Oda.Concrete.Smooth

