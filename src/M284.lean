import M283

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

def Pane.Checkered (P:Pane X n t) (B:α→Bool):Prop :=
  B P.a=B P.d ∧ B P.b=(!B P.a) ∧ B P.c=(!B P.a)

theorem Pane.Checkered.swapped (h:P.Checkered B):P.swap.Checkered B:=
  ⟨h.1,h.2.2,h.2.1⟩

theorem Pane.binary (P:Pane X n t) (D:Double X n t) (h:Balanced B X) (ξ:Bool):
    P.Checkered B ∨ ∃Q:Pane X n t,Q.Duo B ξ:=by
  have w:=h n t D _ _ _ _ P.block
  have g: P.Checkered B ∨ P.Duo B ξ ∨ P.Duo B (!ξ) ∨ P.swap.Duo B ξ ∨ P.swap.Duo B (!ξ):=by
    unfold Pane.Checkered Pane.Duo
    simp only [Pane.swap]
    revert w
    generalize B P.a=a,B P.b=b,B P.c=c,B P.d=d
    cases a <;> cases b <;> cases c <;> cases d <;> cases ξ <;> decide
  rcases g with e|e|e|e|e
  · exact .inl e
  · exact .inr ⟨P,e⟩
  · exact .inr ⟨P.reversal,by simpa using e.rev⟩
  · exact .inr ⟨P.swap,e⟩
  exact .inr ⟨P.swap.reversal,by simpa using e.rev⟩

end Oda.Concrete.Smooth

