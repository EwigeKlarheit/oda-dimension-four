import P149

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

variable {a b : ℝ}

omit [Fintype I] in
theorem upper (L : F.refl.Law z a b) (hx : S.LowSite z i β x) :
    (F.xi x:ℝ)<1+(m+a)*F.zi x+b*(1-F.yi x) := by
  have h := L.test _ hx
  rw [(F.refl_val x).1,(F.refl_val x).2.1,(F.refl_val x).2.2] at h
  push_cast at h
  linarith only [h]

omit [Fintype I] in
theorem symmetric (L : F.Law z a b) : F.exchange.Law z b a := by
  refine ⟨L.hb,L.ha,?_⟩
  intro x hx
  change -b*F.yi x-a*F.zi x < (F.xi x:ℝ)
  linarith only [L.test _ hx]

variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem part00 (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hy : F.yi x≤0) :
    1≤F.xi x := by
  obtain ⟨a,b,L⟩ := F.lo_test A
  have h := L.test _ hx
  have h₁ := mul_nonpos_of_nonneg_of_nonpos L.ha.le (Int.cast_nonpos.mpr hz)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos L.hb.le (Int.cast_nonpos.mpr hy)
  have : (0:ℝ)<F.xi x := by linarith only [h,h₁,h₂]
  exact Int.add_one_le_of_lt (Int.cast_pos.mp this)

omit [Fintype I] in
theorem part01 (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hy : 1≤F.yi x) :
    F.xi x≤m*F.zi x := by
  have h := F.refl.part00 A hx (by rw [(F.refl_val _).1];exact hz)
    (by rw [(F.refl_val _).2.1];omega)
  rw [(F.refl_val _).2.2] at h
  omega

omit [Fintype I] in
theorem part10 (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hy : F.yi x≤0) :
    F.xi x≤m*F.yi x := F.exchange.part01 A hx hy hz

omit [Fintype I] in
theorem part11 (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hy : 1≤F.yi x) :
    1+m*(F.zi x+F.yi x-1)≤F.xi x := by
  have h := F.refl.part10 A hx (by rw [(F.refl_val _).1];exact hz)
    (by rw [(F.refl_val _).2.1];omega)
  rw [(F.refl_val _).2.1,(F.refl_val _).2.2] at h
  linarith only [h]

end Checker
end LastForty

end Oda.Concrete.Smooth
