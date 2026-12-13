import P93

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

/-- Having the top extreme corners of color δ, either color. -/
def Extreme (δ : Bool) : Prop :=
  B (F.l 6)=δ ∧ B (F.l 5)=δ ∧ B (F.l 4)=(!δ) ∧ B (F.l 7)=(!δ)

include F in
omit [Fintype I] in
theorem top_axes :
    S.Triad i (-H) (a • e+b • r) (-(c • e+d • r)) (-s-c • e+(1-d) • r)
      (d • P-c • Q-c • H) (b • P-a • Q+(1-a) • H) := by
  have T := F.axes
  constructor
  all_goals try (simp only [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,map_neg,map_sub,map_add,map_zsmul,T.re,T.rf,T.rg,T.ne,T.nf,T.ng,T.ue,
    T.uf,T.ug,T.we,T.wf,T.wg];simp only [zsmul_eq_mul,Int.cast_id]; linarith only [F.det.det])
  intro x h
  let y := (d • P-c • Q-c • H) x • (a • e+b • r) +
     (b • P-a • Q+(1-a) • H) x • (-(c • e+d • r)) +
     (-H) x • (-s-c • e+(1-d) • r)
  have hr : S.row i (x-y)=0 := by
    simp only [y,map_sub,map_neg,map_add,map_zsmul,T.re,T.rf,T.rg,h,
      smul_zero,add_zero,sub_zero,neg_zero]
  have hn : H (x-y)=0 := by
    simp only [y,AddMonoidHom.neg_apply,map_sub,map_neg,map_add,map_zsmul,T.ne,T.nf,T.ng,
      smul_zero,add_zero,neg_zero,sub_zero]
    simp only [zsmul_eq_mul,Int.cast_id];ring
  have hp : P (x-y)=0 := by
    simp only [y,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
      AddMonoidHom.smul_apply,map_neg,map_sub,map_add,map_zsmul,T.ue,T.uf,T.ug]
    simp only [zsmul_eq_mul,Int.cast_id]
    linear_combination -P x * F.det.det
  have hq : Q (x-y)=0 := by
    simp only [y,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
      AddMonoidHom.smul_apply,map_neg,map_sub,map_add,map_zsmul,T.we,T.wf,T.wg]
    simp only [zsmul_eq_mul,Int.cast_id]
    linear_combination (-H x-Q x) * F.det.det
  have he := F.axes.expand (x-y) hr
  rw [hn,hp,hq,zero_smul,zero_smul,zero_smul,zero_add,zero_add] at he
  exact sub_eq_zero.mp he

end Diagonal
end LastForty

end Oda.Concrete.Smooth
