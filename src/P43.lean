import P42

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
theorem ten_test :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ (v<u → 0<F.test N 3 (-(r+s))) ∧
      ∀ x, S.LowSite z i β x → (F.xi x:ℝ)<1+(m+u)*F.zi x+v*(1-F.yi x) := by
  let L := F.test N 3
  have h₁ := F.comp A 3 2 (by decide)
  have h₂ := F.comp A 3 1 (by decide)
  have h₃ := F.comp A 3 7 (by decide)
  simp only [F.p1,F.p2,F.p3,F.p7,map_add,map_zsmul] at h₁ h₂ h₃
  simp only [zsmul_eq_mul,Int.cast_one,Int.cast_zero] at h₃
  have he : 0<L e := by unfold L;linarith only [h₁]
  have hr : 0<L r := by unfold L;linarith only [h₂]
  have hs : L s+m*L e<0 := by unfold L;linarith only [h₃]
  let u := -L s/L e-m
  let v := L r/L e
  have eq : (m+u)*L e = -L s := by
    unfold u;rw [add_sub_cancel,div_mul_cancel₀ _ he.ne']
  have er : v*L e=L r := div_mul_cancel₀ _ he.ne'
  refine ⟨u,v,?_,div_pos hr he,?_,?_⟩
  · by_contra! le;linarith only [hs,eq,mul_nonpos_of_nonpos_of_nonneg le he.le]
  · intro h
    change 0<L (-(r+s))
    rw [map_neg,map_add]
    have hm := (mul_lt_mul_of_pos_right h he)
    have hp := mul_pos (Int.cast_pos.mpr (show 0<m by have := F.hc;omega)) he
    linarith only [hm,hp,eq,er]
  intro x hx
  have hh := F.site_bound A 3 F.b3 hx
  rw [F.p3,map_add,map_add] at hh
  change L o + F.xi x*L e + F.yi x*L r + F.zi x*L s < L o+L e+L r at hh
  by_contra! le
  have hm := mul_le_mul_of_nonneg_right le he.le
  linarith only [hh,hm,er,congrArg (fun t:ℝ=>F.zi x*t) eq,congrArg (fun t:ℝ=>F.yi x*t) er]

end LastForty.Grid

end Oda.Concrete.Smooth
