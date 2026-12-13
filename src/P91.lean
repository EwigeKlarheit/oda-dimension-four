import P90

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

include F in
omit [Fintype I] in
theorem reversed (u v : ℤ) :
    S.Triad i H (-e) (-r) (s+u • e+v • r)
      (-P + u • H) (-Q + v • H) := by
  have T := F.axes
  constructor <;> simp only [AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,map_neg,map_add,map_zsmul,T.re,T.rf,T.rg,T.ne,T.nf,T.ng,T.ue,
    T.uf,T.ug,T.we,T.wf,T.wg,neg_zero,neg_neg,mul_zero,smul_eq_mul,mul_one,add_zero,zero_add]
  · ring
  · ring
  intro x h
  simp only [smul_add,add_smul,smul_neg,neg_smul,smul_smul,mul_comm (H x)]
  refine (T.expand _ h).trans ?_
  abel

def reverse : Fin 8 → Fin 8 := ![3,2,1,0,7,6,5,4]
theorem reverse_invol : Function.Involutive reverse := by intro j;fin_cases j <;> rfl

def complement : Diagonal S i B X β (o+e+r) (-e) (-r)
    (s+(a+c-1) • e+(b+d-1) • r) H (-P+(a+c-1) • H) (-Q+(b+d-1) • H) a b c d where
  axes := F.reversed _ _
  det := F.det
  l := F.l ∘ reverse
  inj := F.inj.comp reverse_invol.injective
  p0 := F.p3
  p1 := by change X (F.l 2)=_;rw [F.p2];abel
  p2 := by change X (F.l 1)=_;rw [F.p1];abel
  p3 := by change X (F.l 0)=_;rw [F.p0];abel
  p4 := by
    change X (F.l 7)=_
    simp only [F.p7,sub_smul,add_smul,one_smul]
    abel
  p5 := by
    change X (F.l 6)=_
    simp only [F.p6,sub_smul,add_smul,one_smul,smul_neg]
    abel
  p6 := by
    change X (F.l 5)=_
    simp only [F.p5,sub_smul,add_smul,one_smul,smul_neg]
    abel
  p7 := by
    change X (F.l 4)=_
    simp only [F.p4,sub_smul,add_smul,one_smul,smul_neg]
    abel
  b0 := F.b3
  b3 := F.b0
  b1 := F.b2
  b2 := F.b1

end Diagonal
end LastForty

end Oda.Concrete.Smooth
