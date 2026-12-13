import P126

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

omit T [Fintype I] in
theorem cap_aux {p q l r : ℝ}
    (h : F.zi x<0) (k : 0≤F.zi y)
    (hx : F.val p q l x≤r) (hy : F.val p q l y≤r) :
    p*(F.zi y*F.xi x-F.zi x*F.xi y:ℤ) -
    q*(F.zi y*F.Yv x-F.zi x*F.Yv y:ℤ) ≤ r*(F.zi y-F.zi x:ℤ) := by
  push_cast
  unfold val at hx hy
  linarith only [mul_le_mul_of_nonneg_left hx (Int.cast_nonneg k),
    mul_le_mul_of_nonpos_left hy (Int.cast_nonpos.mpr h.le)]

omit [Fintype I] in
theorem cap {p q l : ℝ} (hp : 0<p) (hq : 0<q)
    (hx : S.LowSite z i β x) (hy : S.LowSite z i β y)
    (h : F.zi x<0) (k : 0≤F.zi y) (xp : 1≤F.xi x) (xq : F.Yv x≤0)
    (vx : F.val p q l x≤0 ∧ F.val p q l x≤p-q)
    (vy : F.val p q l y≤0 ∧ F.val p q l y≤p-q) :
    F.xi y≤0 ∧ 1≤F.Yv y := by
  let X := F.zi y*F.xi x-F.zi x*F.xi y
  let Y := F.zi y*F.Yv x-F.zi x*F.Yv y
  let K := F.zi y-F.zi x
  obtain ⟨u,v⟩ := T.middle hx hy h k
  have e : p*X-q*Y≤0 := by
    have g := cap_aux h k vx.1 vy.1
    rw [zero_mul] at g;exact g
  have f : p*X-q*Y≤(p-q)*K := cap_aux h k vx.2 vy.2
  constructor
  · by_contra! bad
    have g : K≤X := by
      unfold K X
      linarith only [le_mul_of_one_le_right k xp,le_mul_of_one_le_right
        (neg_nonneg.mpr h.le) (show 1≤F.xi y from bad)]
    linarith only [f,mul_le_mul_of_nonneg_left (Int.cast_le.mpr g) hp.le,
      mul_lt_mul_of_pos_left (Int.cast_lt.mpr (show Y<K from v g)) hq]
  by_contra! bad
  have g : Y≤0 := sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos k xq).trans
    (mul_nonneg_of_nonpos_of_nonpos h.le (show F.Yv y≤0 by omega)))
  linarith only [e,mul_pos hp (Int.cast_pos.mpr (show 0<X from u g)),
    mul_nonpos_of_nonneg_of_nonpos hq.le (Int.cast_nonpos.mpr g)]

end Rows

end Diagonal
end LastForty

end Oda.Concrete.Smooth
