import M175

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

namespace Wedge
variable [Fintype α] (L:S.Wedge z i B P Q p q a b c d) (A:S.Team z i B N T X)
    (R:S.Outside z i)
include L A R
theorem deep : 0<d:=by
  by_contra! hn
  have hd:d=0:=le_antisymm hn (L.nonneg A R)
  obtain ⟨hb,hc⟩:=L.positive A R
  have he:=L.link.det
  rw[hd,mul_zero,sub_zero] at he
  have hb₁:b=1:=by nlinarith
  have hc₁:c=1:=by nlinarith
  have ha:=(L.locked A R).2.2
  obtain ⟨u,w,M⟩:=A.basis (A.card R) P L.board.height
  let f:= -n-w
  let r:=f (X P.a)-1
  let h:=u (X P.a)
  have fe:f P.e=0:=by
    simp only [f,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply,(left_end P).1,M.we];omega
  have ff:f P.f= -1:=by
    simp only [f,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply,(left_end P).2,M.wf];omega
  have fq:f (X Q.a)=r:=by
    have H:=M.wg;rw[map_sub] at H
    dsimp only [r,f,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply]
    rw[P.block.one,L.board.height];omega
  have q1:=L.link.col₁ f;have q2:=L.link.col₂ f
  rw[fe,ff,hb₁] at q1;rw[fe,ff,hc₁,hd] at q2
  have q3:=L.link.col₁ u;have q4:=L.link.col₂ u
  rw[M.ue,M.uf,hb₁] at q3;rw[M.ue,M.uf,hc₁,hd] at q4
  have ug:=M.ug;rw[map_sub] at ug
  have ue:=M.ue;have uf:=M.uf
  have h0:f (X P.a)=r+1:=by unfold r;omega
  have h1:f (X P.b)=r+1:=by rw[Pane.e,map_sub] at fe;omega
  have h2:f (X P.c)=r:=by rw[Pane.f,map_sub] at ff;omega
  have h3:f (X P.d)=r:=by rw[P.d_eq,map_add,map_add,fe,ff];omega
  have h4:f (X Q.b)=r+1:=by rw[Pane.e,map_sub] at q1;omega
  have h5:f (X Q.c)=r:=by rw[Pane.f,map_sub] at q2;omega
  have h6:f (X Q.d)=r+1:=by rw[Q.d_eq,map_add,map_add];omega
  have u0 :u (X P.a)=h:=rfl
  have u1:u (X P.b)=h+1:=by rw[Pane.e,map_sub] at ue;omega
  have u2:u (X P.c)=h:=by rw[Pane.f,map_sub] at uf;omega
  have u3:u (X P.d)=h+1:=by rw[P.d_eq,map_add,map_add,ue,uf];omega
  have u4:u (X Q.b)=h-a:=by rw[Pane.e,map_sub] at q3;omega
  have u5:u (X Q.c)=h+1:=by rw[Pane.f,map_sub] at q4;omega
  have u6:u (X Q.d)=h-a+1:=by rw[Q.d_eq,map_add,map_add];omega
  have fin(x:α):x=P.a∨x=P.b∨x=P.c∨x=P.d∨x=Q.a∨x=Q.b∨x=Q.c∨x=Q.d:=by
    rcases L.board.D.bound x with e|e
    · rcases (P.block.all _).mp e with e|e|e|e <;> tauto
    have hm:m (X x)=s:=by rw[L.board.row,L.board.base,AddMonoidHom.neg_apply,e]
    have :=(Q.block.all _).mp hm;tauto
  have D:Double X f r:=by
    refine ⟨?_,⟨Q.a,fq⟩,⟨P.a,h0⟩⟩
    intro x;rcases fin x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨p0,p1,p2,p3⟩:=L.board.low
  obtain ⟨t0,t1,t2,t3⟩:=L.board.high
  change B Q.a=true at t0
  change B Q.b=false at t1
  change B Q.c=false at t2
  change B Q.d=false at t3
  change B P.b=true at p1
  change B P.c=true at p2
  change B P.d=true at p3
  refine A.no_axis R D ?_ u (h+1) ?_ ?_ ?_ ⟨P.a,by omega⟩
  · refine ⟨Q.c,⟨h5,t2⟩,?_⟩
    rintro x ⟨e,r⟩
    rcases fin x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | omega | exact Bool.noConfusion (p0.symm.trans r) | exact Bool.noConfusion (p2.symm.trans r) | exact Bool.noConfusion (p3.symm.trans r) | exact Bool.noConfusion (t0.symm.trans r)
  · intro x;rcases fin x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · intro x e r;rcases fin x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | exact Bool.noConfusion (p0.symm.trans r) | exact Bool.noConfusion (p2.symm.trans r) | exact Bool.noConfusion (p3.symm.trans r) | exact Bool.noConfusion (t0.symm.trans r)
  intro x e r;rcases fin x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | exact Bool.noConfusion (p0.symm.trans r) | exact Bool.noConfusion (p2.symm.trans r) | exact Bool.noConfusion (p3.symm.trans r) | exact Bool.noConfusion (t0.symm.trans r) | exact Bool.noConfusion (t1.symm.trans r) | exact Bool.noConfusion (t3.symm.trans r)
end Wedge

end Oda.Concrete.Smooth

