import P73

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
variable {F : Grid S i B X β o e r s H P Q 1 0 m 1}
variable {a b u v w l p q : ℝ}
variable (M : F.Slopes z a b u v w l p q)
open Ridge38
variable {w₀ : L4}
variable (A : S.Team z i B N T X) [Fintype α] (R : S.Outside z i)
    (hw : w₀∈F.north z)
    (K : Pit (S.zoneSites z i β) H (F.across w₀) (-Q) w₀)
include M A R hw K

theorem Slopes.right
    (D : Wins (S.zoneSites z i β) H w₀ (asTone (-Q)) x) :
    F.across w₀ w₀ < F.across w₀ x := by
  let n := blade H (-Q) w₀ x
  have e₅ : count n w₀ (X (F.l 5))= F.yy w₀ x := by
    obtain ⟨a,_,c⟩ := F.top5 w₀
    rw [show n=blade H (-Q) w₀ x from rfl,blade_at,Ridge38.det,(F.axes_val hw x).1,
      (F.axes_val hw (X (F.l 5))).1,(F.axes_val hw (X (F.l 5))).2.2,
      (F.axes_val hw x).2.2,a,c];ring
  have eqn : n (X (F.l 5))=n (X (F.l 4)) := by
    simp only [n,blade,F.p5,F.p4,zero_smul,one_smul,add_zero,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,AddMonoidHom.neg_apply,map_add,F.axes.we,F.axes.ne,neg_zero,smul_zero,sub_zero]
  obtain ⟨y,hy,hg⟩ := A.level_reach R (n:=n) (a:=F.l 5) (b:=F.l 4)
    (F.inj.ne (by decide)) eqn.le
  rw [F.b5] at hy
  have hval : n y≤n w₀ :=
    D.blade K 0 1 (by decide) (by decide) (by
      intro y;rw [neg_zero,zero_mul,zero_add,one_mul]) _ hy
  have h' : F.yy w₀ x≤0 := e₅.symm.trans_le (sub_nonpos.mpr (hg.trans hval))
  have hm : 0<(m:ℝ) := Int.cast_pos.mpr F.hc
  have h₁ : F.xx w₀ x<0 := Int.cast_lt_zero.mp ((M.interp hw D.1.1 D.1.2).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (add_pos hm M.hl).le (Int.cast_nonpos.mpr h')))
  have he := (F.axes_val hw x).2.1
  unfold count at he;omega

end LastForty.Grid

end Oda.Concrete.Smooth
