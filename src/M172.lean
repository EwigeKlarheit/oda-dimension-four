import M171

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

structure Wedge (S:Smooth V I) (z:L4) (i:I) (B:α→Bool)
    {X:α→L4} {n m:L4→+ℤ} {t s:ℤ} (P:Pane X n t) (Q:Pane X m s)
    (p q:L4→+ℤ) (a b c d:ℤ) : Prop where
  board : Stack B P Q false
  hp:S.Spear z i false X P.a p
  hq:S.Spear z i true X Q.a q
  direct:Direct P p q
  link:Links P Q a b c d

theorem Stack.orient [Fintype α] (L:Stack B P Q false) (A:S.Team z i B N T X)
    (R:S.Outside z i) (hp:S.Spear z i false X P.a p) (hq:S.Spear z i true X Q.a q)
    (U:Direct P p q):
    ∃(Y:Pane X m s) (a b c d:ℤ), S.Wedge z i B P Y p q a b c d:=by
  obtain ⟨a,b,c,d,h₁,h₂,e|e⟩:=L.links_aux A R
  · exact ⟨Q,a,b,c,d,L,hp,hq,U,h₁,h₂,e⟩
  refine ⟨Q.swap,-c,-d,-a,-b,L.spin,hp,hq,U,?_,?_,?_⟩
  · intro r;change r Q.f=_;rw[h₂];ring
  · intro r;change r Q.e=_;rw[h₁];ring
  linarith only [e]

theorem Stack.wedge [Fintype α] (L:Stack B P Q false) (A:S.Team z i B N T X)
    (R:S.Outside z i):
    ∃(Y:Pane X n t) (Z:Pane X m s) (p q:L4→+ℤ) (a b c d:ℤ), S.Wedge z i B Y Z p q a b c d:=by
  obtain ⟨p,q,hp,hq,ne⟩:=L.pick A R
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨Y,a,b,c,d,H⟩:=L.orient A R hp hq h
    exact ⟨_,_,_,_,a,b,c,d,H⟩
  obtain ⟨Y,a,b,c,d,H⟩:=L.pivot.orient A R hp hq h
  exact ⟨_,_,_,_,a,b,c,d,H⟩

namespace Wedge
variable [Fintype α] (L:S.Wedge z i B P Q p q a b c d) (A:S.Team z i B N T X)
    (R:S.Outside z i)
include L A R
theorem locked : 0<q P.f ∧ 0<p Q.e ∧ 0<a:=by
  obtain ⟨e,f,h⟩:=L.board.interlock A R L.hp L.hq L.direct (L.link.aligned L.direct)
  exact ⟨e,f,L.link.forward L.direct h⟩

theorem pn (h:0≤p Q.f):p Q.e+p Q.f< -p P.e-p P.f:=by
  obtain ⟨_,e,_⟩:=L.locked A R
  have g:=L.board.imbalance A R L.hp e.le h
  obtain ⟨u,v⟩:=L.hp.negative
  unfold sumPos at g
  simp only [AddMonoidHom.neg_apply] at g;omega

theorem qn (h:0≤q P.e):q P.e+q P.f< -q Q.e-q Q.f:=by
  obtain ⟨e,_,_⟩:=L.locked A R
  have g:=L.board.mirror.imbalance A R L.hq h e.le
  obtain ⟨u,v⟩:=L.hq.negative
  unfold sumPos at g
  simp only [AddMonoidHom.neg_apply] at g;omega
end Wedge

end Oda.Concrete.Smooth

