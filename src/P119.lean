import P118

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem same_oriented (p : F.Extreme β) (K : F.Oriented z p) : False := by
  obtain ⟨w,y,P',Q',T,C⟩ := F.unit_edge K A R
  exact Edge35.no_zone R.one T C

/-- Theorem 35.2 for both actual colors. -/
theorem no_same (p : F.Extreme β) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,F',p',K⟩ := F.normalize A R p
  exact F'.same_oriented A R p' K

end Diagonal
end LastForty

end Oda.Concrete.Smooth
