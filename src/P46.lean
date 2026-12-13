import P45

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
include M

omit [Fintype I] in
theorem Slopes.first (e : F.Xten z) : Extension m u v p q := by
  obtain ⟨x,hx,hz,hy⟩ := e
  have hz' : (F.zi x:ℝ)≤ -1 := by exact_mod_cast (show F.zi x≤ -1 by omega)
  have hy' : (1:ℝ)≤F.yi x := by exact_mod_cast hy
  refine ⟨-(F.zi x:ℝ),F.yi x-1,m*(F.zi x:ℝ)-F.xi x,?_,?_,?_,?_⟩
  · linarith only [hz']
  · linarith only [hy']
  · linarith only [M.ten x hx]
  linarith only [M.lo x hx]

omit [Fintype I] in
theorem Slopes.second (e : F.Xboth z) : Extension m p q u v := by
  obtain ⟨x,hx,hz,hy⟩ := e
  have hz' : (F.zi x:ℝ)≤ -1 := by exact_mod_cast (show F.zi x≤ -1 by omega)
  have hy' : (F.yi x:ℝ)≤0 := by exact_mod_cast hy
  refine ⟨-(F.zi x:ℝ),-(F.yi x:ℝ),F.xi x-1,?_,?_,?_,?_⟩
  · linarith only [hz']
  · linarith only [hy']
  · linarith only [M.lo x hx]
  linarith only [M.ten x hx]

omit [Fintype I] in
theorem Slopes.se (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hy : 1≤F.yi x) :
    F.xi x≤m*F.zi x := by
  have hp := mul_nonpos_of_nonneg_of_nonpos M.hu.le (Int.cast_nonpos (R:=ℝ) |>.mpr hz)
  have hq := mul_nonpos_of_nonneg_of_nonpos M.hv.le
    (sub_nonpos.mpr (show (1:ℝ)≤F.yi x by exact_mod_cast hy))
  have he : (F.xi x:ℝ)<m*(F.zi x:ℝ)+1 := by linarith only [hp,hq,M.ten x hx]
  have e : F.xi x<m*F.zi x+1 := by exact_mod_cast he
  omega

omit [Fintype I] in
theorem Slopes.sw (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hy : F.yi x≤0) :
    1≤F.xi x := by
  have hp := mul_nonpos_of_nonneg_of_nonpos M.hp.le (Int.cast_nonpos (R:=ℝ) |>.mpr hz)
  have hq := mul_nonpos_of_nonneg_of_nonpos M.hq.le (Int.cast_nonpos (R:=ℝ) |>.mpr hy)
  have he : 0<(F.xi x:ℝ) := by linarith only [hp,hq,M.lo x hx]
  have := Int.cast_pos.mp he
  omega

end LastForty.Grid

end Oda.Concrete.Smooth
