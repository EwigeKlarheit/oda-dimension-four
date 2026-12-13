import M176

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

structure Lane (S:Smooth V I) (z:L4) (i:I) (B:α→Bool)
    {X:α→L4} {n m:L4→+ℤ} {t s:ℤ} (P:Pane X n t) (Q:Pane X m s)
    (ξ:Bool) (p q:L4→+ℤ) (a b c d:ℤ) (u w:L4→+ℤ) : Prop where
  board : Stack B P Q ξ
  hp:S.Spear z i ξ X P.a p
  hq:S.Spear z i (!ξ) X Q.a q
  direct:Direct P p q
  link:Links P Q a b c d
  ha:0<a
  hb:0<b
  hc:0<c
  hd:0<d
  ue:u P.e=1
  uf:u P.f=0
  we:w P.e=b
  wf:w P.f= -a
  ug:u (X Q.a)=u (X P.a)
  wg:w (X Q.a)=w (X P.a)

theorem Wedge.lane [Fintype α] (L:S.Wedge z i B P Q p q a b c d) (A:S.Team z i B N T X)
    (R:S.Outside z i) : ∃u w,S.Lane z i B P Q false p q a b c d u w:=by
  obtain ⟨u,v,M⟩:=A.basis (A.card R) P L.board.height
  obtain ⟨hb,hc⟩:=L.positive A R
  have ug:=M.ug;have vg:=M.wg;rw[map_sub,sub_eq_zero] at ug vg
  refine ⟨u,b • u-a • v,L.board,L.hp,L.hq,L.direct,L.link,
    (L.locked A R).2.2,hb,hc,L.deep A R,M.ue,M.uf,?_,?_,ug,?_⟩
  all_goals simp [M.ue,M.uf,M.we,M.wf,ug,vg]

omit [Fintype I] in
theorem Lane.reflect (L:S.Lane z i B P Q ξ p q a b c d u w):
    S.Lane z i B Q.swap P.swap (!ξ) q p a c b d w u:=by
  refine ⟨L.board.mirror.pivot.spin,L.hq,by rw[Bool.not_not];exact L.hp,?_,?_,
    L.ha,L.hc,L.hb,L.hd,?_,?_,?_,?_,L.wg.symm,L.ug.symm⟩
  · have h:=L.link.aligned L.direct
    change q Q.f*p Q.e<q Q.e*p Q.f
    unfold Direct at h;linarith only [h]
  · refine ⟨fun r=>?_,fun r=>?_,by rw[mul_comm c];exact L.link.det⟩
    · change r P.f= -a*r Q.f-c*r Q.e;rw[L.link.inverse₂];ring
    change r P.e=b*r Q.f+d*r Q.e;rw[L.link.inverse₁];ring
  · change w Q.f=1;rw[L.link.col₂,L.we,L.wf];linarith only [L.link.det]
  · change w Q.e=0;rw[L.link.col₁,L.we,L.wf];ring
  · change u Q.f=c;rw[L.link.col₂,L.ue,L.uf];ring
  change u Q.e= -a;rw[L.link.col₁,L.ue,L.uf];ring

end Oda.Concrete.Smooth

