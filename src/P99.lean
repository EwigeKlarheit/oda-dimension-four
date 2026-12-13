import P98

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

def Normal (S : Smooth V I) (z : L4) (i : I) (B : α → Bool) (X : α → L4) (β δ : Bool) :=
  ∃ o e r s H P Q a b c d, ∃ F : Diagonal S i B X β o e r s H P Q a b c d,
    ∃p : F.Extreme δ, F.Oriented z p

variable {δ : Bool} (p : F.Extreme δ)

theorem normal_top (H : (F.top p).exchange.Band z) : Normal S z i B X β δ := by
  rcases F.choose_band A R with W|W
  · exact ⟨_,_,_,_,_,_,_,_,_,_,_,F,p,W,H⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,F.exchange,F.exchange_extreme p,W,F.orient_exchange A R p H⟩

include p in
theorem normalize : Normal S z i B X β δ := by
  rcases (F.top p).choose_band A R with W|W
  · exact F.complement.normal_top A R _ (F.orient_complement A R p W)
  exact F.normal_top A R p W

theorem opposite_end (K : F.Oriented z p) :
    (F.top p).complement.Oriented z ((F.top p).complement_extreme (F.top_extreme p)) := by
  have m : ((F.top p).top (F.top_extreme p)).Band z := by
    intro x hx h
    have e := F.top_twice p x
    have y := K.1 x hx (e.1.symm.trans_le h)
    unfold Diagonal.W D
    rw [e.1,e.2.1,e.2.2]
    exact y
  exact ⟨(F.top p).complement_band K.2,(F.top p).orient_complement A R _ m⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
