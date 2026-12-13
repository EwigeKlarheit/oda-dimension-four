import P133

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
theorem impossible_section {u v l : ℝ} (hu : 0<u) (hv : 0≤v)
    (hx : S.LowSite z i β x) (hy : S.LowSite z i β y)
    (h : F.zi x<0) (k : 0≤F.zi y)
    (vx : u≤u*F.xi x-v*F.yi x+l*F.zi x)
    (vy : u≤u*F.xi y-v*F.yi y+l*F.zi y)
    (gx : d*F.xi x+c*(1-F.yi x)≤c*F.zi x)
    (gy : d*F.xi y+c*(1-F.yi y)≤c*F.zi y) :
    False := by
  let X := F.zi y*F.xi x-F.zi x*F.xi y
  let Y := F.zi y*F.yi x-F.zi x*F.yi y
  let K := F.zi y-F.zi x
  have hk : 0<K := sub_pos.mpr (h.trans_le k)
  have g : u*K≤u*X-v*Y := by
    unfold X Y K;push_cast
    linarith only [mul_le_mul_of_nonneg_left vx (Int.cast_nonneg k),
      mul_le_mul_of_nonpos_left vy (Int.cast_nonpos.mpr h.le)]
  have f : d*X+c*(K-Y)≤0 := by
    unfold X Y K
    linarith only [mul_le_mul_of_nonneg_left gx k,mul_le_mul_of_nonpos_left gy h.le]
  have low : 0<T.A*X+T.B₀*Y := by
    unfold X Y
    linarith only [mul_le_mul_of_nonneg_left (T.low _ hx).le k,
      mul_lt_mul_of_pos_left (T.low _ hy) (neg_pos.mpr h)]
  have high : T.C*(X-K)+T.D*(Y-K)<0 := by
    unfold X Y K
    linarith only [mul_le_mul_of_nonneg_left (T.high _ hx).le k,
      mul_lt_mul_of_pos_left (T.high _ hy) (neg_pos.mpr h)]
  have hX : 0<X := by
    by_contra! bad
    have hY : 0<Y := by
      by_contra! hn
      linarith only [low,mul_nonpos_of_nonneg_of_nonpos T.loX.le bad,
        mul_nonpos_of_nonneg_of_nonpos T.loY.le hn]
    linarith only [g,mul_pos hu (Int.cast_pos.mpr hk),
      mul_nonpos_of_nonneg_of_nonpos hu.le (Int.cast_nonpos.mpr bad),
      mul_nonneg hv (Int.cast_nonneg hY.le)]
  have hY : Y<K := by
    by_contra! bad
    have hK : X<K := by
      by_contra! hn
      linarith only [high,mul_nonneg T.hiX.le (sub_nonneg.mpr hn),
        mul_nonneg T.hiY.le (sub_nonneg.mpr bad)]
    linarith only [g,mul_lt_mul_of_pos_left (Int.cast_lt.mpr hK) hu,
      mul_nonneg hv (Int.cast_nonneg (hk.le.trans bad))]
  linarith only [f,mul_pos (show 0<d from F.det.D) hX,
    mul_pos (show 0<c from F.det.C) (sub_pos.mpr hY)]

end Rows

end Diagonal
end LastForty

end Oda.Concrete.Smooth
