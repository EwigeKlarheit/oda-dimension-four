import P43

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

omit [Fintype I] in
theorem hi_test :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ (m:ℝ)<a+b ∧ (a<m → b<m → 0<F.test N 7 (-(r+s))) ∧
      ∀ x, S.LowSite z i β x → (F.xi x:ℝ)<m+1+(m-a)*(F.zi x-1)+(m-b)*(F.yi x-1) := by
  let L := F.test N 7
  have h₁ := F.comp A 7 6 (by decide)
  have h₂ := F.comp A 7 5 (by decide)
  have h₃ := F.comp A 7 3 (by decide)
  have h₄ := F.comp A 7 1 (by decide)
  simp only [F.p1,F.p3,F.p5,F.p6,F.p7,map_add,map_zsmul] at h₁ h₂ h₃ h₄
  simp only [zsmul_eq_mul,Int.cast_one,Int.cast_zero] at h₁ h₂ h₃ h₄
  have he : 0<L e := by unfold L;linarith only [h₁]
  have hr : 0<L r+m*L e := by unfold L;linarith only [h₂]
  have hs : 0<L s+m*L e := by unfold L;linarith only [h₃]
  have hsr : 0<L s+L r+m*L e := by unfold L;linarith only [h₄]
  let a := (L s+m*L e)/L e
  let b := (L r+m*L e)/L e
  have eq : a*L e = L s+m*L e := div_mul_cancel₀ _ he.ne'
  have er : b*L e = L r+m*L e := div_mul_cancel₀ _ he.ne'
  refine ⟨a,b,div_pos hs he,div_pos hr he,?_,?_,?_⟩
  · by_contra! le;linarith only [hsr,eq,er,mul_le_mul_of_nonneg_right le he.le]
  · intro ha hb
    change 0<L (-(r+s))
    rw [map_neg,map_add]
    linarith only [mul_lt_mul_of_pos_right ha he,mul_lt_mul_of_pos_right hb he,eq,er]
  intro x hx
  have hh := F.site_bound A 7 F.b7 hx
  simp only [F.p7,map_add,map_zsmul] at hh
  simp only [zsmul_eq_mul,Int.cast_one,Int.cast_zero] at hh
  by_contra! le
  have hm := mul_le_mul_of_nonneg_right le he.le
  unfold L at eq er
  unfold L at hm
  linarith only [hh,hm,eq,er,congrArg (fun t:ℝ=>F.zi x*t) eq,congrArg (fun t:ℝ=>F.yi x*t) er]

end LastForty.Grid

end Oda.Concrete.Smooth
