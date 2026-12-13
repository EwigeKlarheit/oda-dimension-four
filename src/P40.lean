import P39

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Grid
variable (F : Grid S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem necessary (W : F.Band z) : F.Reach z d ∧ F.Lift z := by
  refine ⟨F.force A R W (zero_le_one.trans F.hd) ?_,fun _ down=>
    F.force A R W (by have := F.hd;omega) down⟩
  intro x hx hk
  exact F.d_value ((W _ hx hk.le).resolve_left (fun e=>hk.ne e.1))

end Grid

/-- §39–40: a mixed diagonal and adjacent square placement of this
orientation cannot occur with positive basis and the low strip (142). -/
theorem Square.impossible [Fintype α] (F : Square S i B X β o e r s H P Q a b c d)
    (A : S.Team z i B N T X) (R : S.Outside z i) (W : F.Band z) : False := by
  obtain ⟨U,L⟩ := F.grid.necessary A R W
  exact F.exclude A R W U L

end LastForty

end Oda.Concrete.Smooth
