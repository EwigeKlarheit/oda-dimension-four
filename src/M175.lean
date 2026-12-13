import M174

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Pane.below_axis (P:Pane X n t) (u:L4→+ℤ) (h:∀a,u (X a)≤u (X P.a)):
    u P.e≤0 ∧ u P.f≤0:=by
  rw[Pane.e,Pane.f,map_sub,map_sub]
  exact ⟨sub_nonpos.mpr (h _),sub_nonpos.mpr (h _)⟩

theorem Pane.fixed_axis (P:Pane X n t) (u:L4→+ℤ) (e:u P.e=0) (f:u P.f=0)
    (a:α) (ha:n (X a)=t):u (X a)=u (X P.a):=by
  rcases (P.block.all _).mp ha with rfl|rfl|rfl|rfl
  · rfl
  · rw[Pane.e,map_sub] at e;omega
  · rw[Pane.f,map_sub] at f;omega
  rw[P.d_eq,map_add,map_add,e,f,add_zero,add_zero]

theorem Team.no_axis [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (D:Double X n t) (h:∃! a,n (X a)=t ∧ B a=false)
    (u:L4→+ℤ) (v:ℤ)
    (cap:∀a,u (X a)≤v)
    (lux:∀a,n (X a)=t→B a=false→u (X a)=v)
    (hux:∀a,n (X a)=t+1→B a=true→u (X a)=v)
    (dark:∃a,u (X a)<v):False:=by
  obtain ⟨P,Q,p,q,a,b,c,d,L⟩:=A.three_wedge R D h
  have ha:= (L.locked A R).2.2
  have hb:= (L.positive A R).1
  have ep:=lux _ P.block.one L.board.low.1
  have eq:=hux _ L.board.height L.board.high.1
  obtain ⟨h₁,h₂⟩:=P.below_axis u (by rw[ep];exact cap)
  have h₃:=(Q.below_axis u (by rw[eq];exact cap)).1
  rw[L.link.col₁] at h₃
  have he:u P.e=0:=by
    by_contra! ne
    linarith only [h₃,mul_neg_of_pos_of_neg ha (lt_of_le_of_ne h₁ ne),
      mul_nonpos_of_nonneg_of_nonpos hb.le h₂]
  have hf:u P.f=0:=by
    by_contra! ne
    linarith only [h₃,mul_neg_of_pos_of_neg hb (lt_of_le_of_ne h₂ ne),
      mul_nonpos_of_nonneg_of_nonpos ha.le h₁]
  obtain ⟨x,hx⟩:=dark
  rcases D.bound x with g|g
  · exact hx.ne ((P.fixed_axis u he hf x g).trans ep)
  have g₁:u Q.e=0:=by rw[L.link.col₁,he,hf];ring
  have g₂:u Q.f=0:=by rw[L.link.col₂,he,hf];ring
  exact hx.ne ((Q.fixed_axis u g₁ g₂ x (by rw[AddMonoidHom.neg_apply,g])).trans eq)

end Oda.Concrete.Smooth

