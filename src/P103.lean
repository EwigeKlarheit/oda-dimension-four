import P102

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

include F in
omit [Fintype I] in
theorem cut_inverse (w v x : L4) (he : H v=H w+1) :
    let f := cut (-H) (d • P-c • Q-c • H) v w
    let g := cut (-H) (b • P-a • Q+(1-a) • H) v w
    cut H P w v x-cut H P w v v=a*(f x-f v)-c*(g x-g v) ∧
    cut H Q w v x-cut H Q w v v=b*(f x-f v)-d*(g x-g v) := by
  intro f g
  simp only [cut,f,g,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,he]
  constructor
  · linear_combination -(P x-P v-(P v-P w)*(H x-(H w+1))) * F.det.det
  linear_combination -(Q x-Q v-(Q v-Q w)*(H x-(H w+1))) * F.det.det

end Diagonal
end LastForty

end Oda.Concrete.Smooth
