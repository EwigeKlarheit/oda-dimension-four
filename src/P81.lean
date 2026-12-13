import P80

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
theorem band (ord : T.B₀*T.C<T.A*T.D) : F.Band z := by
  intro x hx hz
  rcases T.pair hx hz with h|h
  · exact .inr h
  have e : F.zi x=0 := by
    rcases hz.lt_or_eq with lt|eq
    · have h' := T.swap.orient hx lt h.2.1
      change T.A*T.D<T.B₀*T.C at h'
      exact (ord.not_gt h').elim
    exact eq
  have h' : F.xi x≤F.zi x*(c+a-1) := h.2.2
  rw [e,zero_mul] at h'
  exact .inl ⟨e,h',h.2.1⟩

omit [Fintype I] in
theorem nondecreasing (ord : T.B₀*T.C<T.A*T.D)
    (hx : S.LowSite z i β x) (hw : F.W x) (hy : S.LowSite z i β y) (hv : F.W y)
    (h : F.xi x<F.xi y) : F.yi y≤F.yi x := by
  by_contra! bad
  have g := T.low _ hx
  have e := T.high _ hy
  rw [hw.1,mul_zero,add_zero] at g
  rw [hv.1,mul_zero,add_zero] at e
  have hx' := mul_le_mul_of_nonneg_left (show F.xi x≤F.xi y-1 by omega) T.hiX.le
  have hy' := mul_le_mul_of_nonneg_left (show F.yi x≤F.yi y-1 by omega) T.hiY.le
  have hi : T.C*F.xi x+T.D*F.yi x<0 := by linarith only [e,hx',hy']
  linarith only [mul_lt_mul_of_pos_left g T.hiY,mul_lt_mul_of_pos_left hi T.loY,
    mul_le_mul_of_nonpos_right ord.le hw.2.1]

end Rows

end Diagonal
end LastForty

end Oda.Concrete.Smooth
