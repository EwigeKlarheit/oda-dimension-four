import P34

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Grid
variable (F : Grid S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem above (γ : Bool) :
    ∃ x, S.LowSite z i γ x ∧ H o + 1 < H x := by
  have aux (j k : Fin 8) (hne : j≠k) (hj : B (F.l j)=γ) (hk : B (F.l k)=γ)
      (ej : H (X (F.l j))=H o+1) (ek : H (X (F.l k))=H o+1) :
      ∃ x, S.LowSite z i γ x ∧ H o + 1 < H x := by
    obtain ⟨x,hx,h⟩ := A.strict_reach R (a:=F.l j) (b:=F.l k) (n:=H)
      (F.inj.ne hne.symm) (ej.trans ek.symm) (hk.trans hj.symm)
      ⟨s,F.axes.rg,by rw [F.axes.ng];decide⟩
    rw [hj] at hx
    exact ⟨x,hx,ej.symm.trans_lt h⟩
  by_cases h:β=γ
  · apply aux 5 7 (by decide) (F.b5.trans h) (F.b7.trans h) <;>
      simp only [F.p5,F.p7,map_add,map_zsmul,F.axes.ne,F.axes.nf,F.axes.ng,smul_zero,add_zero]
  have he : (!β)=γ := by exact (show ∀ x y:Bool,x≠y → (!x)=y by decide) _ _ h
  apply aux 4 6 (by decide) ((F.other A R 4 (by decide)).trans he)
    ((F.other A R 6 (by decide)).trans he) <;>
    simp only [F.p4,F.p6,map_add,map_zsmul,F.axes.ne,F.axes.nf,F.axes.ng,smul_zero,add_zero]

theorem low :
    ∃ x, S.LowSite z i (!β) x ∧ F.cost x < F.cost (X (F.l 1)) := by
  have eh : F.cost (X (F.l 4))-F.cost o=d-1 := by
    rw [F.cost_eq,F.p4]
    simp only [ji,ui,xi,yi,zi,map_add,F.axes.ug,F.axes.wg,F.axes.ng,add_sub_cancel_left]
    ring
  have ek : F.cost (X (F.l 6))-F.cost o=d-1 := by
    rw [F.cost_eq,F.p6]
    simp only [ji,ui,xi,yi,zi,map_add,map_zsmul,F.axes.ug,F.axes.wg,F.axes.ue,F.axes.we,
      F.axes.uf,F.axes.wf,F.axes.ne,F.axes.nf,F.axes.ng]
    simp only [zsmul_eq_mul,Int.cast_id]
    ring
  have hc := F.other A R 4 (by decide)
  obtain ⟨x,hx,h⟩ := A.strict_reach R (a:=F.l 4) (b:=F.l 6) (n:= -F.cost)
    (F.inj.ne (by decide)) (by rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply];omega)
    ((F.other A R 6 (by decide)).trans hc.symm)
    ⟨e,F.axes.re,by
      have he := F.cost_one
      rw [F.p1,map_add] at he
      rw [AddMonoidHom.neg_apply];have := F.hd;omega⟩
  rw [hc] at hx
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at h
  exact ⟨x,hx,by have := F.cost_one;omega⟩

end Grid
end LastForty

end Oda.Concrete.Smooth
