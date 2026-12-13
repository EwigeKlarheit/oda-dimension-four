import P87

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

theorem left (D : Wins (S.zoneSites z i β) H w
      (asTone ((-d) • F.across w + c • Q)) x) :
    F.across w x < F.across w w := by
  let J := (-d) • F.across w + c • Q
  let n := blade H J w x
  have hv := F.axes_val hw.1.2
  have eq (y) : count J w y =
      -d*(F.xx w y-F.zi y*c) + c*(F.yy w y-F.zi y*F.yi w) := by
    rw [←(hv y).2.2,←(hv y).2.1]
    simp only [J,count,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    ring
  have e₄ : count n w (X (F.l 4))= F.uu w x := by
    obtain ⟨l,p,q⟩ := F.top4 w
    rw [show n=blade H J w x from rfl,blade_at,Ridge38.det,(hv x).1,
      (hv (X (F.l 4))).1,eq,eq,l,p,q,uu];ring
  have e₆ : count n w (X (F.l 6))= F.uu w x := by
    obtain ⟨l,p,q⟩ := F.top6 w
    rw [show n=blade H J w x from rfl,blade_at,Ridge38.det,(hv x).1,
      (hv (X (F.l 6))).1,eq,eq,l,p,q,uu];ring
  have eqn : n (X (F.l 4))=n (X (F.l 6)) :=
    sub_left_inj.mp (e₄.trans e₆.symm)
  have he : n e=count H w x * (-d) := by
    simp only [n,blade,J,across,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,
      AddMonoidHom.add_apply,zsmul_eq_mul,Int.cast_id,F.axes.ne,F.axes.ue,F.axes.we]; ring
  obtain ⟨y,hy,hg⟩ := A.strict_reach R (n:=n) (a:=F.l 4) (b:=F.l 6)
    (F.inj.ne (by decide)) eqn (lo.2.trans lo.1.symm) ⟨e,F.axes.re,
      by rw [he];exact mul_ne_zero (sub_pos.mpr D.1.2).ne' (neg_ne_zero.mpr
        (show 0<d from F.det.D).ne')⟩
  rw [lo.1] at hy
  have hval : n y≤n w :=
    D.blade K d c (zero_le_one.trans F.det.D) (zero_le_one.trans F.det.C) (by
      intro y
      simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]) _ hy
  have hu : F.uu w x<0 := e₄.symm.trans_lt (sub_neg.mpr (hg.trans_le hval))
  exact sub_neg.mp ((hv x).2.1.trans_lt (sub_neg.mpr (F.quadrant A lo hw D.1.1 D.1.2 hu.le).1))

end Diagonal
end LastForty

end Oda.Concrete.Smooth
