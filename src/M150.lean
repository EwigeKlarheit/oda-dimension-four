import M149

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {c d:α}
def levelwt [Fintype α] (B:α→Bool) (X:α→L4) (n:L4→+ℤ) (t:ℤ) :=
  ∑ a:α, if n (X a)=t then (B a).toNat else 0

theorem Block.count [Fintype α] (L:Block X n t a b c d) (B:α→Bool):
    levelwt B X n t=countFour (B a) (B b) (B c) (B d):=by
  classical
  have e:Finset.univ.filter (fun q=>n (X q)=t) = ({a,b,c,d}:Finset α):=by
    ext q;simp[L.all q]
  unfold levelwt countFour
  rw[←Finset.sum_filter,e,Finset.sum_insert (by simp[L.ab,L.ac,L.ad]),
    Finset.sum_insert (by simp[L.bc,L.bd]),Finset.sum_insert (by simp[L.cd]),Finset.sum_singleton]
  omega

theorem Team.sumwt [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) (D:Double X n t):
    levelwt B X n t + levelwt B X (-n) (-(t+1))=4:=by
  have h:=A.quartet R true
  rw[Fintype.card_subtype,Finset.card_filter] at h
  unfold levelwt
  refine Eq.trans ?_ h
  rw[←Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro a
  simp only [AddMonoidHom.neg_apply,neg_inj]
  rcases D.bound a with e|e <;> cases B a <;> simp[e]

def Pane.Single (P:Pane X n t) (B:α→Bool) (c:Bool):Prop:=
  B P.a=c ∧ B P.b= !c ∧ B P.c= !c ∧ B P.d= !c

def Pane.stepB (P:Pane X n t) : Pane X n t:=⟨P.b,P.a,P.d,P.c,
  (by
    have h:=P.block
    refine ⟨h.ab.symm,h.bd,h.bc,h.ad,h.ac,h.cd.symm,?_⟩
    intro l;rw[h.all];tauto),P.corner.symm⟩

def Pane.stepC (P:Pane X n t) : Pane X n t:=P.swap.stepB

theorem Pane.align [Fintype α] (P:Pane X n t) (B:α→Bool) (b:Bool)
    (h:levelwt B X n t=if b then 1 else 3) : ∃Q:Pane X n t,Q.Single B b:=by
  rw[P.block.count B] at h
  have sel: ∀k l m p c:Bool, countFour k l m p=(if c then 1 else 3) →
      (k=c ∧ l= !c ∧ m= !c ∧ p= !c) ∨
      (l=c ∧ k= !c ∧ p= !c ∧ m= !c) ∨
      (m=c ∧ k= !c ∧ p= !c ∧ l= !c) ∨
      (p=c ∧ l= !c ∧ m= !c ∧ k= !c):= by decide
  rcases sel _ _ _ _ b h with e|e|e|e
  · exact ⟨P,e⟩
  · exact ⟨P.stepB,e⟩
  · exact ⟨P.stepC,e⟩
  exact ⟨P.opp,e⟩

end Oda.Concrete.Smooth

