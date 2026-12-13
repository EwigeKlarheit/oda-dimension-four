import P69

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
variable {F : Grid S i B X β o e r s H P Q 1 0 m 1}
variable {a b u v w l p q : ℝ}
variable (M : F.Slopes z a b u v w l p q)
open Ridge38
variable {w₀ : L4}

include M
variable {y₀ : L4}
omit [Fintype I] in
theorem Slopes.segment (h₀ : ¬ F.Xboth z)
    (hx : S.LowSite z i β x) (hx' : F.zi x<0)
    (hy : S.LowSite z i β y₀) (hy' : 0<F.zi y₀) :
    let X := F.zi y₀ * F.xi x - F.zi x * F.xi y₀
    let Y := F.zi y₀ * F.yi x - F.zi x * F.yi y₀
    let K := F.zi y₀-F.zi x
    X<K ∧ 0<Y ∧ (X≤0 ∨ K≤Y) := by
  intro X Y K
  have h₁ : 1≤F.yi x := by
    by_contra! neg
    exact h₀ ⟨_,hx,hx',by omega⟩
  have hp : (0:ℝ)<F.zi y₀ := Int.cast_pos.mpr hy'
  have hn : (0:ℝ)< -(F.zi x:ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hx')
  have k : 0<K := sub_pos.mpr (hx'.trans hy')
  rcases le_or_gt (F.yi y₀) 0 with ey|ey
  · have l := M.se hx hx'.le h₁
    have r : F.xi y₀≤m*F.yi y₀ := M.symm.se hy ey hy'
    have lx := l.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.hc) hx'.le)
    have ly := r.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.hc) ey)
    have low : X≤0 := sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hy'.le lx).trans
      (mul_nonneg_of_nonpos_of_nonpos hx'.le ly))
    refine ⟨low.trans_lt k,?_,.inl low⟩
    have g : -q*(Y:ℝ)<(X:ℝ) := by
      unfold X Y;push_cast
      linarith only [mul_lt_mul_of_pos_left (M.lo _ hx) hp,mul_lt_mul_of_pos_left (M.lo _ hy) hn]
    by_contra! bad
    exact g.not_ge ((Int.cast_nonpos.mpr low).trans
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr M.hq.le) (Int.cast_nonpos.mpr bad)))
  have hi : K≤Y := by
    unfold K Y
    linarith only [le_mul_of_one_le_right hy'.le h₁,
      le_mul_of_one_le_right (neg_nonneg.mpr hx'.le) (show 1≤F.yi y₀ by omega)]
  refine ⟨?_,k.trans_le hi,.inr hi⟩
  have g : (X:ℝ)<K+v*((K:ℝ)-Y) := by
    unfold X Y K;push_cast
    linarith only [mul_lt_mul_of_pos_left (M.ten _ hx) hp,mul_lt_mul_of_pos_left (M.ten _ hy) hn]
  exact Int.cast_lt.mp (g.trans_le (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos M.hv.le (sub_nonpos.mpr (Int.cast_le.mpr hi)))))

end LastForty.Grid

end Oda.Concrete.Smooth
