import P71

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
open Ridge38
variable {w₀ : L4}

include M
omit [Fintype I] in
theorem Slopes.interp (hw : w₀∈F.north z) (hx : x∈S.zoneSites z i β)
    (hg : H w₀<H x) :
    (F.xx w₀ x:ℝ) < (m+l)*F.yy w₀ x := by
  have hi := M.one _ hw.1
  rw [hw.2.1,Int.cast_zero] at hi
  have hz : 1≤F.zi x := by
    have t := hw.2.1
    unfold zi at t ⊢
    omega
  have hl : 0≤(F.zi x:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hz)
  have h := mul_le_mul_of_nonneg_left hi.le hl
  unfold xx yy;push_cast
  linarith only [M.one _ hx,h]

omit M [Fintype I] in
theorem top5 (F : Grid S i B X β o e r s H P Q 1 0 m 1) (w : L4) :
    F.zi (X (F.l 5))=1 ∧ F.xx w (X (F.l 5))=0 ∧ F.yy w (X (F.l 5))=0 := by
  simp only [xx,yy,xi,yi,zi,F.p5,one_smul,zero_smul,map_add,add_zero,F.axes.ue,F.axes.we,
    F.axes.ug,F.axes.wg,F.axes.ne,F.axes.ng,add_sub_cancel_left,sub_self,zero_mul]
  ring_nf;tauto

omit M [Fintype I] in
theorem top7 (F : Grid S i B X β o e r s H P Q 1 0 m 1) (w : L4) :
    F.zi (X (F.l 7))=1 ∧ F.xx w (X (F.l 7))=m ∧ F.yy w (X (F.l 7))=1 := by
  simp only [xx,yy,xi,yi,zi,F.p7,map_add,map_zsmul,F.axes.ue,F.axes.we,
    F.axes.ug,F.axes.wg,F.axes.ne,F.axes.ng,F.axes.nf,F.axes.uf,F.axes.wf]
  simp only [zsmul_eq_mul,Int.cast_id]
  refine ⟨?_,?_,?_⟩ <;> ring

end LastForty.Grid

end Oda.Concrete.Smooth
