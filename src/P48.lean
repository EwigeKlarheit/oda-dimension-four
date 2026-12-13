import P47

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty.Grid
open Oda.Exterior.CaseII
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}
variable (F : Grid S i B X β o e r s H P Q 1 0 m 1)

def north (z : L4) := {x : L4 | S.LowSite z i β x ∧ F.zi x=0 ∧ F.yi x≤0}

def corner (z : L4) :=
  ∃ w∈F.north z, ∀ x∈F.north z, F.xi x≤F.xi w ∧ F.yi w≤F.yi x

def pair (x : L4) : ℕ × ℕ := ((-F.yi x).toNat,(F.xi x-1).toNat)

variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem north_site (hy : ¬ F.Xboth z) : (F.north z).Nonempty := by
  have h₁ := F.other A R 1 (by decide)
  have h₂ := F.other A R 2 (by decide)
  obtain ⟨x,hx,fit⟩ := A.opposite_fit R (a:=F.l 1) (b:=F.l 2)
    (F.inj.ne (by decide)) (h₂.trans h₁.symm)
  rw [h₁,Bool.not_not] at hx
  have hz : F.zi x≤0 := sub_nonpos.mpr (A.fit_low R (F.rise A R)
    (show H (X (F.l 1))=H o by rw [F.p1,map_add,F.axes.ne,add_zero]) fit)
  have hs : F.yi x≤0 := sub_nonpos.mpr (A.fit_low R (F.exchange.rise A R)
    (show Q (X (F.l 1))=Q o by rw [F.p1,map_add,F.axes.we,add_zero]) fit)
  exact ⟨x,hx,le_antisymm hz (le_of_not_gt (fun lt=>hy ⟨_,hx,lt,hs⟩)),hs⟩

end LastForty.Grid

end Oda.Concrete.Smooth
