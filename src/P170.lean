import P169
import M255

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

/-- Shared column with the standard shear (123), bottom diagonal,
and unknown upper designations. -/
structure Sheet (S : Smooth V I) (i : I) (B : α → Bool) (X : α → L4)
    (β : Bool) (o e r s : L4) (H P Q : L4 →+ ℤ) (m : ℤ) where
  axes : S.Triad i H e r s P Q
  hm : 1≤m
  l : Fin 8 → α
  inj : Function.Injective l
  p0 : X (l 0) = o
  p1 : X (l 1) = o+e
  p2 : X (l 2) = o+r
  p3 : X (l 3) = o+e+r
  p4 : X (l 4) = o+s
  p5 : X (l 5) = o+s+e
  p6 : X (l 6) = o+s+m • e+r
  p7 : X (l 7) = o+s+e+m • e+r
  b0 : B (l 0) = β
  b3 : B (l 3) = β
  b1 : B (l 1)=(!β)
  b2 : B (l 2)=(!β)

namespace Sheet
variable (F : Sheet S i B X β o e r s H P Q m)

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
def refl : Sheet S i B X β (o+e+r) (-e) (-r) (s+m • e) H (-P+m • H) (-Q) m where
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
  b1 := F.b2
  b2 := F.b1

end Sheet
end LastForty

end Oda.Concrete.Smooth
