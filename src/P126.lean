import P125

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
theorem middle (hx : S.LowSite z i β x) (hy : S.LowSite z i β y)
    (h : F.zi x<0) (k : 0≤F.zi y) :
    let X := F.zi y*F.xi x-F.zi x*F.xi y
    let Y := F.zi y*F.Yv x-F.zi x*F.Yv y
    let K := F.zi y-F.zi x
    (Y≤0 → 0<X) ∧ (K≤X → Y<K) := by
  intro X Y K
  have u := mul_le_mul_of_nonneg_left (T.low _ hx).le k
  have v := mul_lt_mul_of_pos_left (T.low _ hy) (neg_pos.mpr h)
  have s := mul_le_mul_of_nonneg_left (T.high _ hx).le k
  have t := mul_lt_mul_of_pos_left (T.high _ hy) (neg_pos.mpr h)
  constructor
  · intro g
    by_contra! bad
    have e := mul_nonpos_of_nonneg_of_nonpos T.loY.le g
    have d := mul_nonpos_of_nonneg_of_nonpos T.loX.le bad
    unfold Y Yv at e;unfold X at d
    linarith only [e,d,u,v]
  intro g
  by_contra! bad
  have e := mul_nonneg T.hiY.le (sub_nonneg.mpr bad)
  have d := mul_nonneg T.hiX.le (sub_nonneg.mpr g)
  unfold Y Yv K at e;unfold X K at d
  linarith only [e,d,s,t]

end Rows

end Diagonal
end LastForty

end Oda.Concrete.Smooth
