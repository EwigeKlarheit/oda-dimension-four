import P105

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

omit [Fintype I] in
theorem cut_triad (hw : S.LowSite z i β w) (h₀ : F.W w)
    (hy : S.LowSite z i β y) (h₁ : F.Vtop p y) :
    S.Triad i H e r (y-w) (cut H P w y) (cut H Q w y) := by
  have T := F.axes
  have h : S.row i (y-w)=0 := by
    have g := (Zone.shelf hy).trans (Zone.shelf hw).symm
    unfold sl at g;rw [map_sub];omega
  have he : H (y-w)=1 := by
    have g := (F.top_good p h₁).1
    have l := h₀.1
    unfold zi at l g;rw [map_sub];omega
  refine ⟨T.re,T.rf,h,T.ne,T.nf,he,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.ne,T.ue,smul_zero,sub_zero]
  · simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.nf,T.uf,smul_zero,sub_zero]
  · simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,he,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [map_sub,sub_self]
  · simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.ne,T.we,smul_zero,sub_zero]
  · simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.nf,T.wf,smul_zero,sub_zero]
  · simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,he,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [map_sub,sub_self]
  intro x hx
  have g := T.expand _ h
  rw [he,map_sub,map_sub,one_smul] at g
  rw [g]
  simp only [cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply]
  simp only [smul_eq_mul]
  rw [sub_smul,sub_smul (Q x),smul_add,smul_add,smul_smul,smul_smul,
    mul_comm (H x),mul_comm (H x)]
  exact (T.expand _ hx).trans (by abel)

end Diagonal
end LastForty

end Oda.Concrete.Smooth
