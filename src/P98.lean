import P97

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

theorem deep (W : F.Band z) : ∃x,S.LowSite z i β x ∧ F.zi x<0 ∧ F.D x := by
  obtain ⟨x,hx,h⟩ := F.below A R
  exact ⟨x,hx,h,(W _ hx h.le).resolve_left (fun h'=>h.ne h'.1)⟩

omit R [Fintype I] [Fintype α] in
theorem fix_band (hx : S.LowSite z i β x) (hz : F.zi x<0) (h : 1≤F.xi x) :
    F.Band z := by
  obtain ⟨T⟩ := F.rows A
  exact T.band (T.orient hx hz h)

variable {δ : Bool} (p : F.Extreme δ)

def Oriented (z : L4) (p : F.Extreme δ) := F.Band z ∧ (F.top p).exchange.Band z

theorem orient_exchange (H : (F.top p).exchange.Band z) :
    (F.exchange.top (F.exchange_extreme p)).exchange.Band z := by
  obtain ⟨x,hx,hg,h⟩ := (F.top p).exchange.deep A R H
  obtain ⟨u,v⟩ := F.top_exchange p x
  apply (F.exchange.top (F.exchange_extreme p)).exchange.fix_band A hx (u.trans_lt hg)
  change 1≤(F.exchange.top (F.exchange_extreme p)).yi x
  rw [v]
  have hx₀ : (F.top p).xi x≤(F.top p).zi x*(c+d-1) := h.2.2
  rw [add_comm c] at hx₀
  omega

theorem orient_complement (H : (F.top p).Band z) :
    (F.complement.top (F.complement_extreme p)).exchange.Band z := by
  obtain ⟨x,hx,hg,h⟩ := (F.top p).deep A R H
  obtain ⟨u,v⟩ := F.top_complement p x
  apply (F.complement.top (F.complement_extreme p)).exchange.fix_band A hx (u.trans_lt hg)
  change 1≤(F.complement.top (F.complement_extreme p)).yi x
  rw [v];have := h.2.2;omega

end Diagonal
end LastForty

end Oda.Concrete.Smooth
