import P173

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

variable [Fintype α] (A : S.Team z i B N T X) (Z : S.Outside z i)
  (L : Pane X n t) (W : Pane X (-n) (-(t+1)))
include A Z

theorem from_shared {m : ℤ} (D : Double X n t) (M : marked B L) (hm : 1≤m)
    (e : W.e=L.e) (f : W.f=m • L.e+L.f) (h : Balanced B X)
    (none : ∀{n m : L4 →+ ℤ} {t s : ℤ} {P : Pane X n t} {Q : Pane X m s}
      {ξ : Bool}, ¬Curb B P Q ξ) : False := by
  have h₀ := W.block.one
  rw [AddMonoidHom.neg_apply,neg_inj] at h₀
  obtain ⟨u,v,J⟩ := A.basis (A.card Z) L h₀
  have base : X W.a=X L.a+(X W.a-X L.a) := by abel
  have F : Sheet S i B X (B L.a) (X L.a) L.e L.f (X W.a-X L.a) n u v m :=
    ⟨J,hm,labels L W,labels_inj A Z L W D,rfl,
      by change X L.b=X L.a+L.e;rw [Pane.e];abel,
      by change X L.c=X L.a+L.f;rw [Pane.f];abel,L.d_eq,base,
      by change X W.b=_;rw [←base,←e,Pane.e];abel,
      by change X W.c=_;rw [←base,add_assoc,←f,Pane.f];abel,
      by change X W.d=_;rw [←base,W.d_eq,e,f];abel,
      rfl,M.1.symm,M.2.1,M.2.2⟩
  exact F.impossible A Z h none

end Normalize
end LastForty

end Oda.Concrete.Smooth
