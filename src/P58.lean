import P57

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

namespace Drop
variable {u y' : V} {e r s : L4} (T : Drop S i j g h k v u y' w H c d)
include T

theorem column (R : L4 →+ ℤ) (hx : S.row i x=0) :
    R x = S.sl j (w+x)*R (S.step v j)+S.sl h (w+x)*R (S.step v h)+
      S.sl k (w+x)*R (S.step v k) := by
  have h₁ := T.tri.base.loss R (w+x)
  have h₂ := T.tri.base.loss R w
  rw [map_add,S.sl_add i,hx,sub_zero] at h₁
  rw [T.zero.1,T.zero.2.1,T.zero.2.2] at h₂
  unfold speed at h₁ h₂
  linear_combination h₂-h₁

theorem index (U : S.Triad i H e r s P Q) :
    H (S.step v h)*P (S.step v k)-H (S.step v k)*P (S.step v h) ∣ S.row j r := by
  let J := fun x=>S.sl j (w+x)
  let C := fun x=>S.sl h (w+x)
  let D := fun x=>S.sl k (w+x)
  refine ⟨J r*(C e*D s-D e*C s)+J s*(C r*D e-D r*C e)+J e*(C s*D r-D s*C r),?_⟩
  have val : S.row j r =
      J r*(H e*P s-P e*H s)+J s*(H r*P e-P r*H e)+J e*(H s*P r-P s*H r) := by
    rw [U.ne,U.ng,U.nf,U.ue,U.uf,U.ug]
    unfold J
    rw [S.sl_add,T.zero.1];ring
  rw [val,T.column H U.re,T.column H U.rg,T.column H U.rf,T.column P U.re,
    T.column P U.rg,T.column P U.rf]
  unfold J C D;ring

end Drop

end Ridge38

end Oda.Concrete.Smooth
