import P74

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
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem no_corner (h₀ : ¬F.Xboth z) (hc : F.corner z) : False := by
  obtain ⟨a,b,u,v,w,l,p,q,M,_⟩ := F.slopes A R
  obtain ⟨w₀,hw,hc⟩ := hc
  have K := M.pit (w₀:=w₀) ⟨hw,hc⟩ h₀ (F.below A R)
  obtain ⟨x,hx,hg⟩ := F.above A R β
  have pos : (Ridge38.upper (S.zoneSites z i β) H w₀).Nonempty :=
    ⟨x,hx,(sub_eq_zero.mp hw.2.1).trans_lt (by omega)⟩
  exact Ridge38.no_swing R.one (F.new_axes w₀) K
    (Ridge38.make_swing (a:=1) (b:=m) (by decide) F.hc pos
      (fun _ h=>M.left A R hw K h) (fun _ h=>M.right A R hw K h))

/-- Case II of (124), for either choice of the color of the smooth deck.
No geometric witnesses, slope data or initial layer confinement required. -/
theorem caseII : False := by
  rcases F.forced_corner A R with ⟨_,h₁,h₂⟩|⟨_,h₁,h₂⟩
  · exact F.no_corner A R h₁ h₂
  exact F.exchange.no_corner A R h₁ h₂

end LastForty.Grid

end Oda.Concrete.Smooth
