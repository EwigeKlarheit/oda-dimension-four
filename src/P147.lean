import P146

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

include F in
omit [Fintype I] in
theorem flipped :
    S.Triad i H (-e) (-r) (s+m • e) (-P+m • H) (-Q) := by
  have T := F.axes
  constructor <;> simp only [AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,map_neg,map_add,map_zsmul,T.re,T.rf,T.rg,T.ne,T.nf,T.ng,T.ue,
    T.uf,T.ug,T.we,T.wf,T.wg,neg_zero,neg_neg,mul_zero,smul_eq_mul,mul_one,add_zero,
    zero_add]
  · ring
  intro x h
  rw [neg_smul,smul_add,add_smul,neg_smul,smul_neg,smul_neg,smul_neg,neg_neg,neg_neg,
    smul_smul,mul_comm (H x)]
  refine (T.expand _ h).trans ?_
  abel


open Diagonal in
def refl : Checker S i B X β (o+e+r) (-e) (-r) (s+m • e) H (-P+m • H) (-Q) m where
  axes := F.flipped
  hm := F.hm
  l := F.l ∘ reverse
  inj := F.inj.comp reverse_invol.injective
  p0 := F.p3
  p1 := by change X (F.l 2)=_;rw [F.p2];abel
  p2 := by change X (F.l 1)=_;rw [F.p1];abel
  p3 := by change X (F.l 0)=_;rw [F.p0];abel
  p4 := by change X (F.l 7)=_;rw [F.p7];abel
  p5 := by change X (F.l 6)=_;rw [F.p6];abel
  p6 := by change X (F.l 5)=_;rw [F.p5,smul_neg];abel
  p7 := by change X (F.l 4)=_;rw [F.p4,smul_neg];abel
  b0 := F.b3
  b3 := F.b0
  b5 := F.b6
  b6 := F.b5

def flipZ := F.exchange.refl.exchange

omit [Fintype I] in
theorem refl_val (x : L4) :
    F.refl.zi x=F.zi x ∧ F.refl.yi x=1-F.yi x ∧ F.refl.xi x=1+m*F.zi x-F.xi x := by
  have U := F.axes
  simp only [xi,yi,zi,map_add,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,U.ne,U.nf,U.ue,U.uf,U.we,U.wf]
  refine ⟨?_,?_,?_⟩ <;> ring

omit [Fintype I] in
theorem flipZ_val (x : L4) :
    F.flipZ.zi x=1-F.zi x ∧ F.flipZ.yi x=F.yi x ∧ F.flipZ.xi x=1+m*F.yi x-F.xi x :=
  ⟨(F.exchange.refl_val x).2.1,(F.exchange.refl_val x).1,(F.exchange.refl_val x).2.2⟩

end Checker
end LastForty

end Oda.Concrete.Smooth
