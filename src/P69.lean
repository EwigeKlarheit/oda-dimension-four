import P68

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
variable (F : Grid S i B X β o e r s H P Q 1 0 m 1)

open Ridge38

def across (w : L4) : L4 →+ ℤ := -P + (1-F.xi w) • H
def xx (w x : L4) := F.xi x - F.xi w + (F.xi w-1)*F.zi x
def yy (w x : L4) := F.yi x + (F.zi x-1)*F.yi w

def peak (z w : L4) := w∈F.north z ∧ ∀ x∈F.north z, F.xi x≤F.xi w ∧ F.yi w≤F.yi x

omit [Fintype I] in
theorem new_axes (w : L4) :
    S.Triad i H (-e) (-r) (s+(1-F.xi w) • e) (F.across w) (-Q) := by
  have T := F.axes
  constructor <;> simp only [across,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,map_neg,map_add,map_zsmul,T.re,T.rf,T.rg,T.ne,T.nf,T.ng,T.ue,
    T.uf,T.ug,T.we,T.wf,T.wg,neg_zero,neg_neg,mul_zero,smul_eq_mul,mul_one,add_zero,
    zero_add]
  · ring
  intro x h
  rw [neg_smul,smul_add,add_smul,neg_smul,smul_neg,smul_neg,smul_neg,neg_neg,neg_neg,
    smul_smul,mul_comm (H x)]
  refine (T.expand _ h).trans ?_
  abel

omit [Fintype I] in
theorem axes_val (hw : w∈F.north z) (x : L4) :
    count H w x=F.zi x ∧ count (F.across w) w x= -F.xx w x ∧
      count (-Q) w x=F.zi x*F.yi w-F.yy w x := by
  have h := hw.2.1
  unfold zi at h
  have hz := sub_eq_zero.mp h
  simp only [count,across,xx,yy,xi,yi,zi,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,hz]
  refine ⟨trivial,?_,?_⟩ <;> ring

end LastForty.Grid

end Oda.Concrete.Smooth
