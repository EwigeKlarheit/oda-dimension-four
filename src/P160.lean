import P159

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
def delta (L : L4 → ℤ) (p : ℤ) (w y x : L4) := L x-L w-p*(L y-L w)

omit [Fintype I] in
theorem cut_val (hw : F.zi w=0) (v x : L4) :
    Diagonal.cut H P w v x-Diagonal.cut H P w v w=delta F.xi (F.zi x) w v x ∧
    Diagonal.cut H Q w v x-Diagonal.cut H Q w v w=delta F.yi (F.zi x) w v x := by
  have he : H w=H o := sub_eq_zero.mp hw
  simp only [delta,Diagonal.cut,xi,yi,zi,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,
    zsmul_eq_mul,Int.cast_id,he]
  constructor <;> ring

omit [Fintype I] in
theorem cut_edge (hw : F.zi w=0) (hv : F.zi y=1) (J : L4 →+ ℤ) :
    Diagonal.cut H J w y y=Diagonal.cut H J w y w := by
  have g : H w=H o := sub_eq_zero.mp hw
  unfold zi at hv
  simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,g]
  linear_combination -(J y-J w) * hv

variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem interpolate (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hs : 1≤F.yi x)
    (hy : S.LowSite z i β y) (ht : F.zi y=1) :
    0<F.yi x-F.zi x*F.yi y ∧ F.xi x-F.zi x*F.xi y<1-F.zi x := by
  have Hm : 0≤m := zero_le_one.trans F.hm
  have nz : (F.zi x:ℝ)≤0 := Int.cast_nonpos.mpr hz
  rcases lt_or_ge (F.yi y) 1 with h|h
  · obtain ⟨a,b,L⟩ := F.lo_test A
    have h₁ := (F.part01 A hx hz hs).trans (mul_nonpos_of_nonneg_of_nonpos Hm hz)
    have h₂ := (F.part10 A hy ht.ge (by omega)).trans
      (mul_nonpos_of_nonneg_of_nonpos Hm (by omega))
    have h₃ : F.xi x-F.zi x*F.xi y≤0 := sub_nonpos.mpr
      (h₁.trans (mul_nonneg_of_nonpos_of_nonpos hz h₂))
    refine ⟨?_,by omega⟩
    have l := L.test _ hy
    rw [ht,Int.cast_one] at l
    by_contra! g
    have g₁ : (F.yi x:ℝ)-F.zi x*F.yi y≤0 := by exact_mod_cast g
    have g₂ : (F.xi x:ℝ)-F.zi x*F.xi y≤0 := by exact_mod_cast h₃
    linarith only [L.test _ hx,mul_le_mul_of_nonpos_left l.le nz,g₂,
      mul_nonpos_of_nonneg_of_nonpos L.hb.le g₁]
  have h₁ : 1-F.zi x≤F.yi x-F.zi x*F.yi y := by
    linarith only [hs,mul_le_mul_of_nonpos_left h hz]
  refine ⟨by omega,?_⟩
  obtain ⟨a,b,L⟩ := F.refl.lo_test A
  have l := F.upper L hy
  rw [ht,Int.cast_one] at l
  have g₁ : (1:ℝ)-F.zi x≤F.yi x-F.zi x*F.yi y := by exact_mod_cast h₁
  have g₂ : (F.xi x:ℝ)-F.zi x*F.xi y<1-F.zi x := by
    linarith only [F.upper L hx,mul_le_mul_of_nonpos_left l.le nz,
      mul_le_mul_of_nonneg_left g₁ L.hb.le]
  exact_mod_cast g₂

end Checker
end LastForty

end Oda.Concrete.Smooth
