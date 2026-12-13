import M62

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Team.transversal [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (hd:S.row i d=0) : ∃f:α≃α,∀a,∃m:L4,m+m=X (f a)+(X a+d):=by
  obtain ⟨_,_,_,_,M⟩:=S.basis_at i
  have hx (a): S.sl i (X a+d)=0:=by
    rw[sl,map_add,hd,add_zero]; exact (A.hit a).fit.1
  choose f hf using (fun a=>A.codes h₀ M (X a+d))
  have he : Function.Injective f:=by
    intro a b e
    apply A.inj M
    have hh := ((hf a).symm.trans (by rw[e])).trans (hf b)
    simp only [shade,Walls.mark,Prod.mk.injEq,decide_eq_decide,sl,map_add] at hh ⊢
    omega
  exact ⟨Equiv.ofBijective f (And.intro he (Finite.surjective_of_injective he)),fun a=>
    let ⟨m,_,hm⟩:=M.middle (A.hit (f a)).fit.1 (hx a) (hf a); ⟨m,hm⟩⟩

theorem Team.four [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (D:Double X n t) :
    Fintype.card {a:α//n (X a)=t}=4:=by
  obtain ⟨a,ha⟩:=D.bottom
  obtain ⟨b,hb⟩:=D.top
  have hd:S.row i (X b-X a)=0:=by
    have h₁:=(A.hit a).fit.1;have h₂:=(A.hit b).fit.1
    rw [map_sub];unfold sl at *;omega
  obtain ⟨f,hf⟩:=A.transversal h₀ hd
  have e(l): n (X l)=t↔¬n (X (f l))=t:=by
    obtain ⟨m,hm⟩:=hf l
    have he:=congrArg n hm
    rw[map_add,map_add,map_add,map_sub] at he
    have :=D.bound l;have :=D.bound (f l)
    omega
  have h:=Fintype.card_congr (f.subtypeEquiv (p:=fun a=>n (X a)=t) (q:=fun a=>¬n (X a)=t) e)
  rw[Fintype.card_subtype_compl,h₀] at h;dsimp only at h;omega

end Oda.Concrete.Smooth

