import P114

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

namespace End
variable (C : End S i j h k v w y)
include C

variable (M : Rope (S.deck i t) H P Q w y)
include M

theorem project (R : L4 →+ ℤ) (hx : S.sl i x=t) (e : R y=R w) :
    R x-R w=S.sl j x*R (S.step v j)+S.sl h x*R (S.step v h) := by
  rw [C.eval R (hx.trans M.base.2.symm),C.along R (M.tip.2.trans M.base.2.symm),
    e,sub_self,mul_zero,add_zero]

theorem unimodular (T : S.Triad i H e r s P Q) :
    let a := P (S.step v j)
    let b := Q (S.step v j)
    let u := P (S.step v h)
    let d := Q (S.step v h)
    (-1)≤a*d-b*u ∧ a*d-b*u≤1 := by
  intro a b u d
  have hi : S.sl i (w+e)=t := by rw [S.sl_add,T.re,M.base.2,sub_zero]
  have hr : S.sl i (w+r)=t := by rw [S.sl_add,T.rf,M.base.2,sub_zero]
  have f := C.project M P hi M.p
  have p := C.project M P hr M.p
  have q := C.project M Q hr M.q
  rw [map_add,T.ue,add_sub_cancel_left] at f
  rw [map_add,T.uf,add_sub_cancel_left] at p
  rw [map_add,T.wf,add_sub_cancel_left] at q
  have dv : a*d-b*u ∣ 1 := by
    refine ⟨S.sl j (w+e)*S.sl h (w+r)-S.sl h (w+e)*S.sl j (w+r),?_⟩
    unfold a b u d
    linear_combination f + (S.sl j (w+e)*P (S.step v j)+S.sl h (w+e)*P (S.step v h))*q -
      (S.sl j (w+e)*Q (S.step v j)+S.sl h (w+e)*Q (S.step v h))*p
  have l := Int.le_of_dvd (show (0:ℤ)<1 by decide) dv
  have r := Int.le_of_dvd (show (0:ℤ)<1 by decide) (neg_dvd.mpr dv)
  omega

end End
end Edge35

end Oda.Concrete.Smooth
