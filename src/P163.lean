import P162

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Checker
variable (F : Checker S i B X β o e r s H P Q m)

open Diagonal
variable {y u : L4}
omit [Fintype I] in
theorem cut_triad (hw : S.LowSite z i β w) (h₀ : F.zi w=0)
    (hy : S.LowSite z i β y) (h₁ : F.zi y=1) :
    S.Triad i H e r (y-w) (Diagonal.cut H P w y) (Diagonal.cut H Q w y) := by
  have T := F.axes
  have h : S.row i (y-w)=0 := by
    have g := (Zone.shelf hy).trans (Zone.shelf hw).symm
    unfold sl at g;rw [map_sub];omega
  have he : H (y-w)=1 := by
    have g := h₁
    have l := h₀
    unfold zi at l g;rw [map_sub];omega
  refine ⟨T.re,T.rf,h,T.ne,T.nf,he,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.ne,T.ue,smul_zero,sub_zero]
  · simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.nf,T.uf,smul_zero,sub_zero]
  · simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,he,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [map_sub,sub_self]
  · simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.ne,T.we,smul_zero,sub_zero]
  · simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,T.nf,T.wf,smul_zero,sub_zero]
  · simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,he,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [map_sub,sub_self]
  intro x hx
  have g := T.expand _ h
  rw [he,map_sub,map_sub,one_smul] at g
  rw [g]
  simp only [Diagonal.cut,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply]
  simp only [smul_eq_mul]
  rw [sub_smul,sub_smul (Q x),smul_add,smul_add,smul_smul,smul_smul,
    mul_comm (H x),mul_comm (H x)]
  exact (T.expand _ hx).trans (by abel)


omit [Fintype I] in
theorem switch (U : S.Triad i H e r s P Q) : S.Triad i H r e s Q P :=
  ⟨U.rf,U.re,U.rg,U.nf,U.ne,U.ng,U.wf,U.we,U.wg,U.uf,U.ue,U.ug,
    fun x hx => (U.expand x hx).trans (by abel)⟩

omit [Fintype I] in
theorem turn (U : S.Triad i H e r s P Q) : S.Triad i H (-e) (-r) s (-P) (-Q) := by
  constructor <;> simp only [map_neg,AddMonoidHom.neg_apply,U.re,U.rf,U.rg,
    U.ne,U.nf,U.ng,U.ue,U.uf,U.ug,U.we,U.wf,U.wg,neg_zero,neg_neg,smul_neg,neg_smul]
  exact U.expand

theorem cut_neg (F J : L4 →+ ℤ) (w y : L4) :
    Diagonal.cut F (-J) w y= -Diagonal.cut F J w y := by
  apply AddMonoidHom.ext
  intro x
  simp only [Diagonal.cut,AddMonoidHom.neg_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
  ring

end Checker
end LastForty

end Oda.Concrete.Smooth
