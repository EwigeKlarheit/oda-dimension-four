import M150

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
theorem weight (D:Double X n t):0<levelwt B X n t ∧ levelwt B X n t<4:=by
  obtain ⟨P⟩:=A.pane (A.card R) D
  rw[P.block.count B]
  have aux(c:Bool):B P.a≠c ∨ B P.b≠c ∨ B P.c≠c ∨ B P.d≠c:=by
    obtain ⟨a,e,h⟩:=A.varied R D P c
    rcases (P.block.all _).mp e with rfl|rfl|rfl|rfl <;> tauto
  have ht:=aux true
  have hf:=aux false
  revert ht hf
  generalize B P.a=a
  generalize B P.b=b
  generalize B P.c=c
  generalize B P.d=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem skew_or_balanced : Balanced B X ∨
    ∃n t,Double X n t ∧ ∃(P:Pane X n t) (Q:Pane X (-n) (-(t+1))),
      P.Single B false ∧ Q.Single B true:=by
  by_cases h:Balanced B X
  · exact .inl h
  right
  have skew:∃n t,Double X n t ∧ levelwt B X n t≠2:=by
    by_contra! ht
    apply h
    intro n t D a b c d L
    exact (L.count B).symm.trans (ht n t D)
  obtain ⟨n,t,D,hh⟩:=skew
  have ex:∃n t,Double X n t ∧ levelwt B X n t=3:=by
    have :=A.sumwt R D
    have :=A.weight R D
    by_cases h:levelwt B X n t=3
    · exact ⟨n,t,D,h⟩
    exact ⟨_,_,D.flip,by omega⟩
  obtain ⟨m,u,E,e⟩:=ex
  obtain ⟨P⟩:=A.pane (A.card R) E
  obtain ⟨Q⟩:=A.pane (A.card R) E.flip
  obtain ⟨P,hp⟩:=P.align B false e
  obtain ⟨Q,hq⟩:=Q.align B true (by have :=A.sumwt R E;change _=1;omega)
  exact ⟨m,u,E,P,Q,hp,hq⟩

end Team

theorem Eight.arrangement [Fintype α] (A:S.Eight z i B N T X) (R:S.Outside z i):
    (Balanced B X ∧ (∀n t,∀P:Pane X n t,∀Q:Pane X (-n) (-(t+1)),Q.e≠P.e ∨ Q.f≠P.f)) ∨
    ∃n t,Double X n t ∧ ∃(P:Pane X n t) (Q:Pane X (-n) (-(t+1))),
      P.Single B false ∧ Q.Single B true:=by
  rcases A.toTeam.skew_or_balanced R with h|h
  · left;refine ⟨h,?_⟩
    intro n t P Q
    by_cases e:Q.e=P.e
    · exact .inr (A.no_translate R h P Q e)
    exact .inl e
  exact .inr h

end Oda.Concrete.Smooth

