import M223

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

theorem Curb.list (L:Curb B P Q ξ) (y:α):
    (y=P.a∨y=P.b∨y=P.c∨y=P.d)∨(y=Q.a∨y=Q.b∨y=Q.c∨y=Q.d):=by
  rcases L.D.bound y with h|h
  · exact .inl ((P.block.all y).mp h)
  exact .inr ((Q.block.all y).mp (by rw[L.row,AddMonoidHom.neg_apply,h,L.base]))

theorem Curb.diff (L:Curb B P Q ξ) {x y:α} (h:n (X x)=t) (j:m (X y)=s):x≠y:=by
  rintro rfl;rw[L.row,L.base,AddMonoidHom.neg_apply,h] at j;omega

omit [Fintype I] in
theorem Lines.wide (L:S.Lines i B P Q ξ p q u w) (J:Balanced B X)
    (h:0<p P.e) : p P.f≠0:=by
  intro hb
  have k:=(L.cross' p).symm.trans L.top.wf
  rw[hb,mul_zero,add_zero] at k
  have ha:p P.e=1:=by
    have e:=Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (show IsUnit (u Q.f*p P.e) by
      rw[k];exact isUnit_one))
    omega
  have h₁:=L.path.1;have h₂:=L.top.we;have h₃:=L.top.wf
  have h₄:=congrArg p P.d_eq;have h₅:=congrArg p Q.d_eq
  simp only[Pane.e,Pane.f,map_sub,map_add] at ha hb h₂ h₃ h₄ h₅
  have g: Double X p (p (X P.a)):=by
    refine ⟨?_,⟨P.a,rfl⟩,⟨P.b,by omega⟩⟩
    intro j;rcases L.L.list j with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> omega
  have k:Block X p (p (X P.a)) P.a P.c Q.a Q.b:=by
    refine ⟨P.block.ac,L.L.diff P.block.one Q.block.one,L.L.diff P.block.one Q.block.two,
      L.L.diff P.block.three Q.block.one,L.L.diff P.block.three Q.block.two,Q.block.ab,?_⟩
    intro j;constructor
    · intro hj;rcases L.L.list j with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> first | omega | tauto
    rintro (rfl|rfl|rfl|rfl) <;> omega
  have f:=J _ _ g _ _ _ _ k
  rw[L.L.low.1,L.L.low.2.2.1,L.L.high.1,L.L.high.2.1] at f
  cases ξ <;> contradiction

end Oda.Concrete.Smooth

