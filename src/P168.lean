import P167

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Checker
variable (F : Checker S i B X β o e r s H P Q m)

open Diagonal
variable {y u : L4}
omit [Fintype I] in
theorem roots (L : F.Low z) (U : F.Ten z) (h₀ : F.W w) (h₁ : F.Top0 y)
    (hx : S.LowSite z i β x) (hz : H x<H w)
    (hu : S.LowSite z i β u) (ht : H y<H u)
    (l : Diagonal.cut H (-Q) w y x-Diagonal.cut H (-Q) w y w= -1)
    (v : Diagonal.cut H (-Q) w y u-Diagonal.cut H (-Q) w y y= -1) :
    F.yi w=0 ∧ F.yi y=0 := by
  rw [F.cut_edge h₀.1 h₁.1] at v
  rw [cut_neg,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at l v
  have lh := (F.cut_val h₀.1 y x).2
  have vh := (F.cut_val h₀.1 y u).2
  have hxz : F.zi x<0 := by have := h₀.1;unfold zi at *;omega
  have huz : 1<F.zi u := by have := h₁.1;unfold zi at *;omega
  have ys := L x hx hxz
  have yt := U u hu huz
  have y₀ := h₀.2
  have y₁ := h₁.2
  unfold delta at lh vh
  rcases le_total (F.yi w) (F.yi y) with p|p
  · have := mul_nonpos_of_nonpos_of_nonneg hxz.le (sub_nonneg.mpr p)
    omega
  have h := mul_le_mul_of_nonpos_right huz.le (sub_nonpos.mpr p)
  rw [one_mul] at h
  omega

end Checker
end LastForty

end Oda.Concrete.Smooth
