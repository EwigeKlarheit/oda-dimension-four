import P83

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable {F : Diagonal S i B X β o e r s H P Q a b c d}
namespace Rows
variable (T : F.Rows z) {y : L4}
include T

omit [Fintype I] in
theorem segment (hx : S.LowSite z i β x) (hx' : F.zi x<0) (hd : F.D x)
    (hy : S.LowSite z i β y) (hy' : 0<F.zi y)
    (h : 1≤F.xi y ∨ F.yi y≤F.zi y*(b+d-1)) :
    let X := F.zi y * F.xi x - F.zi x * F.xi y
    let Y := F.zi y * F.yi x - F.zi x * F.yi y
    let K := F.zi y-F.zi x
    0<X ∧ Y<K ∧ (K≤X ∨ Y≤0) := by
  intro X Y K
  have hk : 0<K := sub_pos.mpr (hx'.trans hy')
  rcases h with h|h
  · have hX : K≤X := by
      unfold X K
      linarith only [le_mul_of_one_le_right hy'.le hd.2.1,
        le_mul_of_one_le_right (neg_nonneg.mpr hx'.le) h]
    refine ⟨hk.trans_le hX,?_,.inl hX⟩
    have hi : T.C*(X-K)+T.D*(Y-K)<0 := by
      unfold X Y K
      linarith only [mul_lt_mul_of_pos_left (T.high _ hx) hy',
        mul_lt_mul_of_pos_left (T.high _ hy) (neg_pos.mpr hx')]
    by_contra! bad
    linarith only [hi,mul_nonneg T.hiX.le (sub_nonneg.mpr hX),
      mul_nonneg T.hiY.le (sub_nonneg.mpr bad)]
  have hY : Y≤0 := by
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left hd.2.2 hy'.le,
      mul_le_mul_of_nonpos_left h hx'.le]
  refine ⟨?_,hY.trans_lt hk,.inr hY⟩
  have low : 0<T.A*X+T.B₀*Y := by
    unfold X Y
    linarith only [mul_lt_mul_of_pos_left (T.low _ hx) hy',
      mul_lt_mul_of_pos_left (T.low _ hy) (neg_pos.mpr hx')]
  apply pos_of_mul_pos_right (a:=T.A) _ T.loX.le
  linarith only [low,mul_nonpos_of_nonneg_of_nonpos T.loY.le hY]

end Rows

end Diagonal
end LastForty

end Oda.Concrete.Smooth
