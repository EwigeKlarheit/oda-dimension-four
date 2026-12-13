import P174

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Eight
open LastForty.Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {n : L4 →+ ℤ}

/-- §42, signed shared step and a bottom diagonal. The only
other branch needed is exclusion of the two adjacent levels
in a possibly different height presentation. -/
theorem no_diag_shared [Fintype α] (A : S.Eight z i B N T X) (R : S.Outside z i)
    (D : Double X n t) (P : Pane X n t) (Q : Pane X (-n) (-(t+1)))
    (B0 : B P.a=B P.d) (B1 : B P.b=(!B P.a)) (B2 : B P.c=(!B P.a))
    (e : Q.e=P.e)
    (none : ∀{n m : L4 →+ ℤ} {t s : ℤ} {P : Pane X n t} {Q : Pane X m s}
      {ξ : Bool}, ¬Curb B P Q ξ) : False := by
  obtain ⟨h,g⟩ := A.even R
  obtain ⟨P',Q',m,M,hm,he,hf⟩ := orient_shared A.toTeam R P Q e
    (B:=B) ⟨B0,B1,B2⟩ (g n t)
  exact from_shared A.toTeam R P' Q' D M hm he hf h none

end Eight

end Oda.Concrete.Smooth
