import P139

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
namespace Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b c d t' : ℤ} {n n' : L4 →+ ℤ}
  {R : Pane X n t} {U : Pane X n' t'}

def marked (B : α → Bool) (R : Pane X n t) :=
  B R.a=B R.d ∧ B R.b=(!B R.a) ∧ B R.c=(!B R.a)

def turn (R : Pane X n t) : Pane X n t :=
  ⟨R.b,R.a,R.d,R.c,(by
    have h := R.block
    refine ⟨h.ab.symm,h.bd,h.bc,h.ad,h.ac,h.cd.symm,?_⟩
    intro l;rw [h.all];tauto),R.corner.symm⟩

def across (R : Pane X n t) := (turn R.swap).swap

theorem turn_e (R : Pane X n t) : (turn R).e= -R.e := by
  change X R.a-X R.b= -(X R.b-X R.a)
  abel

theorem turn_f (R : Pane X n t) : (turn R).f=R.f := by
  change X R.d-X R.b=X R.c-X R.a
  rw [show X R.d=X R.b+X R.c-X R.a by rw [←R.corner];abel]
  abel

theorem across_e (R : Pane X n t) : (across R).e=R.e := turn_f R.swap
theorem across_f (R : Pane X n t) : (across R).f= -R.f := turn_e R.swap

theorem marked.across (M : marked B R) : marked B (Normalize.across R) := by
  change B R.c=B R.b ∧ B R.d=(!B R.c) ∧ B R.a=(!B R.c)
  rw [M.2.2,M.2.1,Bool.not_not,M.1];exact ⟨rfl,rfl,rfl⟩

structure Base (R : Pane X n t) (U : Pane X n' t') (a b c d : ℤ) : Prop where
  left : U.e=a • R.e+b • R.f
  right : U.f=c • R.e+d • R.f
  det : a*d-b*c=1 ∨ a*d-b*c= -1

def separate (R : Pane X n t) (U : Pane X n' t') :=
  ∀u,u=R.e ∨ u=R.f → ∀w,w=U.e ∨ w=U.f → u≠w ∧ u≠ -w

theorem unit {u v : ℤ} (h : u*v=1 ∨ u*v= -1) : u=1 ∨ u= -1 := by
  have dv : u∣1 := by
    rcases h with e|e
    · exact ⟨v,e.symm⟩
    exact ⟨-v,by rw [mul_neg,e,neg_neg]⟩
  have := Int.le_of_dvd (show (0:ℤ)<1 by decide) dv
  have := Int.le_of_dvd (show (0:ℤ)<1 by decide) (neg_dvd.mpr dv)
  have g : u≠0 := by intro e;subst u;rw [zero_mul] at h;omega
  omega

end Normalize
end LastForty

end Oda.Concrete.Smooth
