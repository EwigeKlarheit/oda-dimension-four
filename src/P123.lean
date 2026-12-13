import P122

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
include K

theorem rise_low : Rise (S.zoneSites z i β) (-asTone H) (-asTone H o) := by
  obtain ⟨x,hx,hg⟩ := F.below A R
  obtain ⟨y,hy,h⟩ := F.W_site A R K.1
  have e : H y=H o := sub_eq_zero.mp h.1
  refine ⟨zoneSites_finite R.one _,⟨x,hx,?_⟩,⟨y,hy,?_⟩⟩
  · exact neg_lt_neg (Int.cast_lt.mpr (sub_neg.mp hg))
  exact neg_le_neg (Int.cast_le.mpr e.ge)

theorem tilt_positive (D : F.belt z p q l) (hp : 0≤p) (hq : 0≤q) (ht : 0<p+q) :
    0<l := by
  obtain ⟨x,hx,h⟩ := F.belt_low D
  obtain ⟨y,hy,hw⟩ := F.W_site A R K.1
  obtain ⟨xp,xq⟩ := F.go_down K hx.1 h
  obtain ⟨yp,yq⟩ := F.W_types hw
  have e : F.val p q l x≤F.val p q l y := by
    rw [←F.scan_eq,←F.scan_eq];exact sub_le_sub_left (hx.2 _ hy) _
  unfold val at e
  rw [hw.1,Int.cast_zero,mul_zero] at e
  by_contra! hn
  linarith only [e,ht,mul_nonneg_of_nonpos_of_nonpos hn (Int.cast_nonpos.mpr h.le),
    le_mul_of_one_le_right hp (by exact_mod_cast xp : (1:ℝ)≤F.xi x),
    mul_nonpos_of_nonneg_of_nonpos hq (Int.cast_nonpos.mpr xq),
    mul_nonpos_of_nonneg_of_nonpos hp (Int.cast_nonpos.mpr yp),
    le_mul_of_one_le_right hq (by exact_mod_cast yq : (1:ℝ)≤F.Yv y)]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
