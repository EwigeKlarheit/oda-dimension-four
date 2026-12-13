import P101

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable {p : F.Extreme β} (K : F.Oriented z p) {y : L4}

/-- Projection along a height-one chord, evaluated against a row. -/
def cut (H J : L4 →+ ℤ) (w v : L4) := J-(J v-J w) • H

omit [Fintype I] in
theorem cut_val (hw : F.W w) (v x : L4) :
    cut H P w v x-cut H P w v w=F.xi x-F.xi w-F.zi x*(F.xi v-F.xi w) ∧
    cut H Q w v x-cut H Q w v w=F.yi x-F.yi w-F.zi x*(F.yi v-F.yi w) := by
  have he : H w=H o := sub_eq_zero.mp hw.1
  simp only [cut,xi,yi,zi,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,
    zsmul_eq_mul,Int.cast_id,he]
  constructor <;> ring

omit [Fintype I] in
theorem cut_edge (hw : F.W w) (hv : F.Vtop p y) (J : L4 →+ ℤ) :
    cut H J w y y=cut H J w y w := by
  have g : H w=H o := sub_eq_zero.mp hw.1
  have u := (F.top_good p hv).1
  unfold zi at u
  simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,g]
  linear_combination -(J y-J w) * u

variable (A : S.Team z i B N T X)
include A

omit [Fintype I] in
theorem cut_low_aux (W : F.Band z) (hw : F.W w) (hy : S.LowSite z i β y)
    (e : F.zi y=1) (g : 1≤F.xi y ∨ F.yi y≤F.zi y*(b+d-1))
    (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hn : ¬F.W x) :
    cut H P w y w<cut H P w y x ∧ cut H Q w y x<cut H Q w y w := by
  have hd := (W x hx hz).resolve_left hn
  have l := F.cut_val hw y x
  rcases hz.lt_or_eq with h|h
  · obtain ⟨T⟩ := F.rows A
    obtain ⟨x₁,x₂,_⟩ := T.segment hx h hd hy (by omega)
      g
    rw [e] at x₁ x₂
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0≤1-F.zi x by omega) hw.2.1
    have h₂ := le_mul_of_one_le_right (show 0≤1-F.zi x by omega) hw.2.2
    constructor <;> linarith only [l.1,l.2,x₁,x₂,h₁,h₂]
  rw [h,zero_mul,zero_mul] at l
  have t := hd.2.2
  rw [h,zero_mul] at t
  have := hw.2
  have := hd.2.1
  omega

include K in
omit [Fintype I] in
theorem cut_low (hw : F.W w) (hy : S.LowSite z i β y) (hv : F.Vtop p y)
    (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hn : ¬F.W x) :
    cut H P w y w<cut H P w y x ∧ cut H Q w y x<cut H Q w y w := by
  obtain ⟨e,g,_⟩ := F.top_good p hv
  exact F.cut_low_aux A K.1 hw hy e
    (.inl (le_trans (le_add_of_le_of_nonneg F.det.A (zero_le_one.trans F.det.C)) g)) hx hz hn

end Diagonal
end LastForty

end Oda.Concrete.Smooth
