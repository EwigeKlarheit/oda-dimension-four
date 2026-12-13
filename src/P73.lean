import P72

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

theorem Slopes.left
    (D : Wins (S.zoneSites z i β) H w₀
      (asTone ((-1:ℤ) • F.across w₀ + m • (-Q))) x) :
    F.across w₀ x < F.across w₀ w₀ := by
  let J := (-1:ℤ) • F.across w₀ + m • (-Q)
  let n := blade H J w₀ x
  have eq (y) : count J w₀ y = F.xx w₀ y + m*(F.zi y*F.yi w₀-F.yy w₀ y) := by
    rw [←(F.axes_val hw y).2.2,←neg_neg (F.xx w₀ y),←(F.axes_val hw y).2.1]
    simp only [J,count,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    ring
  have e₅ : count n w₀ (X (F.l 5))= m*F.yy w₀ x-F.xx w₀ x := by
    obtain ⟨a,b,c⟩ := F.top5 w₀
    rw [show n=blade H J w₀ x from rfl,blade_at,Ridge38.det,(F.axes_val hw x).1,
      (F.axes_val hw (X (F.l 5))).1,eq,eq,a,b,c];ring
  have e₇ : count n w₀ (X (F.l 7))= m*F.yy w₀ x-F.xx w₀ x := by
    obtain ⟨a,b,c⟩ := F.top7 w₀
    rw [show n=blade H J w₀ x from rfl,blade_at,Ridge38.det,(F.axes_val hw x).1,
      (F.axes_val hw (X (F.l 7))).1,eq,eq,a,b,c];ring
  have eqn : n (X (F.l 5))=n (X (F.l 7)) :=
    sub_left_inj.mp (e₅.trans e₇.symm)
  have he : n e=count H w₀ x := by
    simp only [n,blade,J,across,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,
      AddMonoidHom.add_apply,AddMonoidHom.neg_apply,zsmul_eq_mul,Int.cast_id,F.axes.ne,
      F.axes.ue,F.axes.we];ring
  obtain ⟨y,hy,hg⟩ := A.strict_reach R (n:=n) (a:=F.l 5) (b:=F.l 7)
    (F.inj.ne (by decide)) eqn (F.b7.trans F.b5.symm) ⟨e,F.axes.re,
      he.symm ▸ (show count H w₀ x≠0 from (sub_pos.mpr D.1.2).ne')⟩
  rw [F.b5] at hy
  have hval : n y≤n w₀ :=
    D.blade K 1 m (by decide) (zero_le_one.trans F.hc) (by
      intro y
      simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]) _ hy
  have up : m*F.yy w₀ x<F.xx w₀ x :=
    sub_neg.mp (e₅.symm.trans_lt (sub_neg.mpr (hg.trans_le hval)))
  have up' : (m:ℝ)*F.yy w₀ x<F.xx w₀ x := by exact_mod_cast up
  have hi := M.interp hw D.1.1 D.1.2
  have hp : 0<F.yy w₀ x := by
    by_contra! h
    linarith only [up',hi,mul_nonpos_of_nonneg_of_nonpos M.hl.le (Int.cast_nonpos.mpr h)]
  have hv := (mul_pos (show 0<m from F.hc) hp).trans up
  have he := (F.axes_val hw x).2.1
  unfold count at he;omega

end LastForty.Grid

end Oda.Concrete.Smooth
