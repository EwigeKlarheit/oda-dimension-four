import P92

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

theorem no_parallel (h : F.UpperPair ∨ F.LowerPair) : False := by
  rcases F.choose_band A R with W|W
  · exact h.elim (fun h=>F.no_upper A R h W) (fun h=>F.no_lower A R h W)
  have g := F.complement_band W
  exact h.elim (fun h=>F.complement.no_lower A R ⟨h.2,h.1⟩ g)
    (fun h=>F.complement.no_upper A R ⟨h.2,h.1⟩ g)

/-- A diagonal in one level precludes any adjacent pair of its color
on the other, when there is no shared step. No orientation of the
confined set, no top test data and no disk witness are assumed. -/
theorem no_adjacent (h : F.UpperPair ∨ F.LowerPair ∨
    F.exchange.UpperPair ∨ F.exchange.LowerPair) : False := by
  rcases h with h|h|h
  · exact F.no_parallel A R (.inl h)
  · exact F.no_parallel A R (.inr h)
  exact F.exchange.no_parallel A R h

end Diagonal
end LastForty

end Oda.Concrete.Smooth
