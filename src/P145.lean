import P144

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Team
open LastForty.Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {n : L4 →+ ℤ}

/-- §42, all cases with no shared step and one distinguished
diagonal. The upper level, either body and all signs are unrestricted. -/
theorem no_diag_distinct [Fintype α] (A : S.Team z i B N T X) (R : S.Outside z i)
    (D : Double X n t) (P : Pane X n t) (Q : Pane X (-n) (-(t+1)))
    (B0 : B P.a=B P.d) (B1 : B P.b=(!B P.a)) (B2 : B P.c=(!B P.a))
    (ne : ∀u,u=P.e ∨ u=P.f → ∀w,w=Q.e ∨ w=Q.f → u≠w ∧ u≠ -w) : False := by
  obtain ⟨_,_,_,_,G⟩ := plane_basis A R P Q
  obtain ⟨P',Q',_,_,_,_,M,H,V⟩ := G.positive (B:=B) ⟨B0,B1,B2⟩ ne
  exact from_positive A R P' Q' D M H V

end Team

end Oda.Concrete.Smooth
