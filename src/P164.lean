import P163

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

open Diagonal
variable {y u : L4}
def W (x : L4) := F.zi x=0 ∧ F.yi x≤0
def Top0 (x : L4) := F.zi x=1 ∧ F.yi x≤0
def Top1 (x : L4) := F.zi x=1 ∧ 1≤F.yi x

omit [Fintype I] in
theorem low_else (L : F.Low z) (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hn : ¬F.W x) :
    1≤F.yi x := by
  rcases hz.lt_or_eq with h|h
  · exact L _ hx h
  unfold W at hn;omega

omit [Fintype I] in
theorem ten_else (L : F.Ten z) (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hn : ¬F.Top0 x) :
    1≤F.yi x := by
  rcases hz.lt_or_eq with h|h
  · exact L _ hx h
  unfold Top0 at hn;omega

omit [Fintype I] in
theorem eleven_else (L : F.Eleven z) (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hn : ¬F.Top1 x) :
    F.yi x≤0 := by
  rcases hz.lt_or_eq with h|h
  · exact L _ hx h
  unfold Top1 at hn;omega

variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem bottom_site (L : F.Low z) : ∃x, S.LowSite z i β x ∧ F.W x := by
  obtain ⟨x,hx,hz,hy⟩ := F.corner A R
  exact ⟨x,hx,hz.eq_or_lt.resolve_right (fun l => not_lt.mpr hy (L _ hx l)),hy⟩

theorem ten_site (U : F.Ten z) : ∃x, S.LowSite z i β x ∧ F.Top0 x := by
  obtain ⟨x,hx,hz,hy⟩ := F.flipZ.corner A R
  rw [(F.flipZ_val x).1] at hz
  rw [(F.flipZ_val x).2.1] at hy
  refine ⟨x,hx,?_,hy⟩
  by_contra e
  have := U _ hx (by omega)
  omega

theorem eleven_site (U : F.Eleven z) : ∃x, S.LowSite z i β x ∧ F.Top1 x := by
  obtain ⟨x,hx,hz,hy⟩ := F.flipZ.refl.corner A R
  rw [(F.flipZ.refl_val x).1,(F.flipZ_val x).1] at hz
  rw [(F.flipZ.refl_val x).2.1,(F.flipZ_val x).2.1] at hy
  refine ⟨x,hx,?_,by omega⟩
  by_contra e
  have := U _ hx (by omega)
  omega

end Checker
end LastForty

end Oda.Concrete.Smooth
