import P84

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

open Ridge38

def across (w : L4) : L4 →+ ℤ := P - (c-F.xi w) • H
def xx (w x : L4) := F.xi x + (F.zi x-1)*F.xi w
def yy (w x : L4) := F.yi x + (F.zi x-1)*F.yi w
def uu (w x : L4) := d*F.xx w x-c*F.yy w x
def tt (w x : L4) := -b*F.xx w x+a*F.yy w x

omit [Fintype I] in
theorem new_axes (w : L4) :
    S.Triad i H e r (s+(c-F.xi w) • e) (F.across w) Q := by
  have T := F.axes
  constructor <;> simp only [across,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,map_add,map_zsmul,T.re,T.rf,T.rg,T.ne,T.nf,T.ng,T.ue,
    T.uf,T.ug,T.we,T.wf,T.wg,mul_zero,smul_eq_mul,mul_one,add_zero,sub_zero]
  · ring
  intro x h
  rw [sub_smul,smul_add,smul_smul,mul_comm (H x)]
  refine (T.expand _ h).trans ?_
  abel

omit [Fintype I] in
theorem axes_val (hw : F.W w) (x : L4) :
    count H w x=F.zi x ∧ count (F.across w) w x= F.xx w x-F.zi x*c ∧
      count Q w x=F.yy w x-F.zi x*F.yi w := by
  have hz : H w=H o := sub_eq_zero.mp hw.1
  simp only [count,across,xx,yy,xi,yi,zi,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,hz]
  refine ⟨trivial,?_,?_⟩ <;> ring

omit [Fintype I] in
theorem top4 (w : L4) :
    F.zi (X (F.l 4))=1 ∧ F.xx w (X (F.l 4))=0 ∧ F.yy w (X (F.l 4))=0 := by
  simp only [xx,yy,xi,yi,zi,F.p4,map_add,F.axes.ug,F.axes.wg,F.axes.ng]
  refine ⟨?_,?_,?_⟩ <;> ring

omit [Fintype I] in
theorem top6 (w : L4) :
    F.zi (X (F.l 6))=1 ∧ F.xx w (X (F.l 6))=c ∧ F.yy w (X (F.l 6))=d := by
  simp only [xx,yy,xi,yi,zi,F.p6,map_add,map_zsmul,F.axes.ue,F.axes.we,
    F.axes.ug,F.axes.wg,F.axes.ne,F.axes.ng,F.axes.nf,F.axes.uf,F.axes.wf]
  simp only [zsmul_eq_mul,Int.cast_id]
  refine ⟨?_,?_,?_⟩ <;> ring

end Diagonal
end LastForty

end Oda.Concrete.Smooth
