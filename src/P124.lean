import P123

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
variable {E : F.Extreme (!β)} (K : F.Oriented z E) {p q l : ℝ} {y : L4}
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem bottom_strict (hp : 0<p) (hq : 0<q)
    (hx : Summit (S.zoneSites z i β) (F.scan p q l) x) :
    F.val p q l x < 0 ∧ F.val p q l x < p-q := by
  obtain ⟨g,_,r,s,_⟩ := F.ladder p q l
  rw [←F.scan_eq] at g r s ⊢
  have e₀ := A.tone_reach R (a:=F.l 0) (b:=F.l 2) (F:=F.scan p q l)
    (by linarith only [r,g,hq]) (by rw [F.b0];exact hx)
  have e₃ := A.tone_reach R (a:=F.l 3) (b:=F.l 2) (F:=F.scan p q l)
    (by linarith only [r,s,hp]) (by rw [F.b3];exact hx)
  constructor <;> linarith only [g,s,e₀,e₃]

theorem other_strict (hp : 0≤p) (hq : 0≤q) (hl : 0<l)
    (hx : Summit (S.zoneSites z i (!β)) (-F.scan p q l) x) :
    p < F.val p q l x := by
  obtain ⟨_,g,_,_,r⟩ := F.ladder p q l
  rw [←F.val_opp] at g r ⊢
  have u : (1:ℝ)≤a := by exact_mod_cast F.det.A
  have v : (1:ℝ)≤d := by exact_mod_cast F.det.D
  have e := A.tone_reach R (a:=F.l 1) (b:=F.l 5) (F:= -F.scan p q l)
    (by linarith only [g,r,hl,le_mul_of_one_le_right hp u,mul_nonneg hq (sub_nonneg.mpr v)])
    (by rw [F.b1];exact hx)
  linarith only [g,e]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
