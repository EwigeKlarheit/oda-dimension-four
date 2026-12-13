import P79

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
theorem plane (hx : S.LowSite z i β x) (hz : F.zi x≤0) :
    0<T.A*F.xi x+T.B₀*F.yi x ∧
      T.C*(F.xi x-1-F.zi x*(a+c-1))+T.D*(F.yi x-1-F.zi x*(b+d-1))<0 := by
  constructor
  · linarith only [T.low _ hx,mul_nonpos_of_nonneg_of_nonpos T.rise.le hz]
  linarith only [T.high _ hx,mul_nonneg_of_nonpos_of_nonpos T.fall.le hz]

omit [Fintype I] in
theorem east (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hp : 1≤F.xi x) : F.D x := by
  have a₁ := F.det.A
  have a₂ := F.det.C
  have non := mul_nonpos_of_nonpos_of_nonneg hz (show 0≤a+c-1 by omega)
  have lo := mul_nonneg T.hiX.le (show 0≤F.xi x-1-F.zi x*(a+c-1) by omega)
  refine ⟨hz,hp,?_⟩
  by_contra! bad
  linarith only [lo,(T.plane hx hz).2,mul_nonneg T.hiY.le
    (show 0≤F.yi x-1-F.zi x*(b+d-1) by omega)]

omit [Fintype I] in
theorem pair (hx : S.LowSite z i β x) (hz : F.zi x≤0) :
    F.D x ∨ F.exchange.D x := by
  by_cases h : 1≤F.xi x
  · exact .inl (T.east hx hz h)
  right
  apply T.swap.east hx hz
  change 1≤F.yi x
  by_contra! bad
  linarith only [(T.plane hx hz).1,
    mul_nonpos_of_nonneg_of_nonpos T.loX.le (show F.xi x≤0 by omega),
    mul_nonpos_of_nonneg_of_nonpos T.loY.le (show F.yi x≤0 by omega)]

omit [Fintype I] in
theorem orient (hx : S.LowSite z i β x) (hz : F.zi x<0) (hp : 1≤F.xi x) :
    T.B₀*T.C<T.A*T.D := by
  have h₁ := F.det.A
  have h₂ := F.det.C
  have h₃ := F.det.B
  have h₄ := F.det.D
  obtain ⟨lo,hi⟩ := T.plane hx hz.le
  have u := mul_le_mul_of_nonpos_left (show 1≤a+c-1 by omega) hz.le
  have v := mul_le_mul_of_nonpos_left (show 1≤b+d-1 by omega) hz.le
  have h : T.C*F.xi x+T.D*F.yi x<0 := by
    linarith only [hi,mul_nonpos_of_nonneg_of_nonpos T.hiX.le
      (show 1+F.zi x*(a+c-1)≤0 by omega),mul_nonpos_of_nonneg_of_nonpos T.hiY.le
      (show 1+F.zi x*(b+d-1)≤0 by omega)]
  by_contra! bad
  linarith only [mul_lt_mul_of_pos_left lo T.hiY,mul_lt_mul_of_pos_left h T.loY,
    mul_le_mul_of_nonneg_right bad (show 0≤F.xi x by omega)]

end Rows

end Diagonal
end LastForty

end Oda.Concrete.Smooth
