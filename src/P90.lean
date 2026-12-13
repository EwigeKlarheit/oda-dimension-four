import P89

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
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

open Ridge38

theorem no_lower (lo : F.LowerPair) (W : F.Band z) : False := by
  obtain ⟨w,hw⟩ := F.summit A R W
  have K := F.pit A R hw lo W
  obtain ⟨x,hx,hg⟩ := A.strict_reach R (a:=F.l 4) (b:=F.l 6) (n:=H)
    (F.inj.ne (by decide)) (by
      simp only [F.p4,F.p6,map_add,map_zsmul,F.axes.ne,F.axes.nf,smul_zero,add_zero])
    (lo.2.trans lo.1.symm) ⟨s,F.axes.rg,by rw [F.axes.ng];decide⟩
  rw [lo.1] at hx
  rw [F.p4,map_add,F.axes.ng] at hg
  have pos : (Ridge38.upper (S.zoneSites z i β) H w).Nonempty :=
    ⟨x,hx,(sub_eq_zero.mp hw.1.2.1).trans_lt (by omega)⟩
  exact no_swing R.one (F.new_axes w) K (make_swing (a:=d) (b:=c) F.det.D F.det.C pos
    (fun _ h=>F.left A R hw lo K h) (fun _ h=>F.right A R hw lo K h))

theorem no_upper (hi : F.UpperPair) (W : F.Band z) : False :=
  (F.square hi).impossible A R W

end Diagonal
end LastForty

end Oda.Concrete.Smooth
