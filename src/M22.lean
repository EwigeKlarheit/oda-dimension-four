import M21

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
theorem quartet (c:Bool) : Fintype.card {a//B a=c}=4:=by
  have :=A.total R c;have :=A.card R;omega

theorem blade (hab:a≠b) (hc:B b=B a) :
    ∃u:R4,S.normal i u=0 ∧ extend (N b) u=1 ∧
      ∀l,B l=B a→l≠a→l≠b→extend (N l) u=0:=by
  classical
  let f:=fun l:{l//B l=B a}=>if l.val=b then (1:ℝ) else 0
  obtain ⟨u,hu,hv⟩:=(A.aim R (B a)).dual (A.quartet R _) ⟨a,rfl⟩ f
  refine ⟨u,hu,?_,?_⟩
  · exact (hv ⟨b,hc⟩ (fun e=>hab.symm (congrArg Subtype.val e))).trans (if_pos rfl)
  intro l hl ha hb
  exact (hv ⟨l,hl⟩ (fun e=>ha (congrArg Subtype.val e))).trans (if_neg hb)

theorem force (c:Bool) {d:R4} (hd:d≠0) (hi:S.normal i d=0) :
    ∃l,B l=c ∧ ∀r:L4→+ℤ,S.Legal z i (B l) r (r (X l)) → extend r d<0:=by
  classical
  by_contra! h
  have aux(l):∃r:L4→+ℤ,S.Legal z i (B l) r (r (X l)) ∧ (B l=c→0≤extend r d):=by
    by_cases hh:B l=c
    · obtain ⟨r,hr,he⟩:=h l hh
      exact ⟨r,hr,fun _=>he⟩
    exact ⟨N l,A.clean l,fun e=>(hh e).elim⟩
  choose Y hy he using aux
  obtain ⟨l,hl⟩:=(A.rotate R hy).aim R c _ hd hi
  exact hl.not_ge (he _ l.property)

end Team

end Oda.Concrete.Smooth

