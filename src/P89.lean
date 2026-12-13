import P88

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
variable (hw : F.peak z w) (lo : F.LowerPair)
    (K : Pit (S.zoneSites z i β) H (F.across w) Q w)
include hw lo K

theorem right (D : Wins (S.zoneSites z i β) H w (asTone Q) x) :
    F.across w w < F.across w x := by
  let n := blade H Q w x
  have hv := F.axes_val hw.1.2
  have e₆ : count n w (X (F.l 6))= F.zi x*d-F.yy w x := by
    obtain ⟨l,_,q⟩ := F.top6 w
    rw [show n=blade H Q w x from rfl,blade_at,Ridge38.det,(hv x).1,
      (hv (X (F.l 6))).1,(hv (X (F.l 6))).2.2,(hv x).2.2,l,q];ring
  have eqn : n (X (F.l 6))≤n (X (F.l 7)) := by
    have he : n e=0 := by
      simp only [n,blade,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,F.axes.we,
        F.axes.ne,smul_zero,sub_zero]
    have hr : n r=count H w x := by
      simp only [n,blade,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,F.axes.wf,
        F.axes.nf,smul_zero,sub_zero,zsmul_eq_mul,Int.cast_id,mul_one]
    simp only [F.p6,F.p7,map_add,map_zsmul,he,hr]
    simp only [zsmul_eq_mul,Int.cast_id]
    linarith only [mul_pos (show 0<b from F.det.B)
      (show 0<count H w x from sub_pos.mpr D.1.2)]
  obtain ⟨y,hy,hg⟩ := A.level_reach R (n:=n) (a:=F.l 6) (b:=F.l 7)
    (F.inj.ne (by decide)) eqn
  rw [lo.2] at hy
  have hval : n y≤n w :=
    D.blade K 0 1 (by decide) (by decide) (by
      intro y;rw [neg_zero,zero_mul,zero_add,one_mul]) _ hy
  have h' : F.zi x*d≤F.yy w x := sub_nonpos.mp (e₆.symm.trans_le (sub_nonpos.mpr (hg.trans hval)))
  have hu : 0<F.uu w x := by
    by_contra! h
    exact h'.not_gt (F.quadrant A lo hw D.1.1 D.1.2 h).2
  have g : F.zi x*c<F.xx w x := by
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans F.det.D)
    unfold uu at hu
    linarith only [hu,mul_le_mul_of_nonneg_left h' (zero_le_one.trans F.det.C)]
  exact sub_pos.mp (lt_of_lt_of_eq (sub_pos.mpr g) (hv x).2.1.symm)

end Diagonal
end LastForty

end Oda.Concrete.Smooth
