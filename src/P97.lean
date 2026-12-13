import P96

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
variable {δ : Bool} (p : F.Extreme δ)

omit [Fintype I] in
theorem top_twice (x : L4) :
    ((F.top p).top (F.top_extreme p)).zi x=F.zi x ∧
    ((F.top p).top (F.top_extreme p)).xi x=F.xi x ∧
    ((F.top p).top (F.top_extreme p)).yi x=F.yi x := by
  obtain ⟨e,u,v⟩ := (F.top p).top_coords (F.top_extreme p) x
  rw [e,u,v,ui,ti,(F.top_coords p x).1]
  refine ⟨?_,?_,?_⟩
  · ring
  · linear_combination -(F.inverse_coords p x).1
  linear_combination -(F.inverse_coords p x).2

omit [Fintype I] in
theorem top_complement (x : L4) :
    (F.complement.top (F.complement_extreme p)).zi x=(F.top p).zi x ∧
    (F.complement.top (F.complement_extreme p)).yi x=
      1+(F.top p).zi x*(b+a-1)-(F.top p).yi x := by
  obtain ⟨e,_,v⟩ := F.complement.top_coords (F.complement_extreme p) x
  obtain ⟨l,u,g⟩ := F.complement_coords x
  rw [e,v,ti,l,u,g,(F.top_coords p x).1,(F.top_coords p x).2.2,ti]
  refine ⟨rfl,?_⟩
  linear_combination -F.zi x * F.det.det

omit [Fintype I] in
theorem top_exchange (x : L4) :
    (F.exchange.top (F.exchange_extreme p)).zi x=(F.top p).zi x ∧
    (F.exchange.top (F.exchange_extreme p)).yi x=
      1+(F.top p).zi x*(d+c-1)-(F.top p).xi x := by
  obtain ⟨l,_,g⟩ := F.exchange.top_coords (F.exchange_extreme p) x
  rw [l,g,ti,(F.top_coords p x).1,(F.top_coords p x).2.1,ui]
  change 1-F.zi x=1-F.zi x ∧
    -(-c*F.yi x+d*F.xi x)+d*(1-F.zi x)+F.zi x=_
  exact ⟨rfl,by ring⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
