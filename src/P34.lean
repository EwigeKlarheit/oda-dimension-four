import P33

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


omit [Fintype I] in
theorem origin : S.sl i o=0 := by rw [←F.p0]; exact (A.hit _).fit.1

omit [Fintype I] in
theorem strict (j k : Fin 8) (hne : j≠k) :
    N (F.l j) (X (F.l k)) < N (F.l j) (X (F.l j)) := A.below (F.inj.ne hne.symm)

theorem below [Fintype α] (R : S.Outside z i) :
    ∃ x, S.LowSite z i β x ∧ F.zi x<0 := by
  obtain ⟨x,hx,h⟩ := A.strict_reach R (a:=F.l 0) (b:=F.l 3) (n:= -H)
    (F.inj.ne (by decide)) (by
      rw [F.p0,F.p3,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_add,map_add,
        F.axes.ne,F.axes.nf,add_zero,add_zero]) (F.b3.trans F.b0.symm)
    ⟨s,F.axes.rg,by rw [AddMonoidHom.neg_apply,F.axes.ng];decide⟩
  rw [F.b0] at hx
  rw [F.p0,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at h
  exact ⟨x,hx,by unfold zi;omega⟩

variable [Fintype α] (R : S.Outside z i)
include R

theorem rise : Double X H (H o) := by
  have he : Function.Surjective F.l := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨F.inj,by rw [Fintype.card_fin,A.card R]⟩ |>.2
  refine ⟨?_,⟨F.l 0,by rw [F.p0]⟩,F.l 4,by rw [F.p4,map_add,F.axes.ng]⟩
  intro l
  obtain ⟨j,rfl⟩ := he l
  fin_cases j <;> simp [-zsmul_eq_mul,F.p0,F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,
    F.axes.ne,F.axes.nf,F.axes.ng]

theorem other (j : Fin 8) (hj : j≠0 ∧ j≠3 ∧ j≠5 ∧ j≠7) :
    B (F.l j)=(!β) := by
  have hm : ¬ B (F.l j)=β := by
    intro m
    let d : Fin 5 → Fin 8 := ![0,3,5,7,j]
    have hd : Function.Injective d := by
      intro u v h
      apply (show ∀ a b, d a=d b → a=b by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [d] <;> omega) _ _ h
    have hc (u : Fin 5) : B (F.l (d u))=β := by
      fin_cases u <;> simp [d,F.b0,F.b3,F.b5,F.b7,m]
    let f : Fin 5 → {a//B a=β} := fun u=>⟨F.l (d u),hc u⟩
    have h := Fintype.card_le_of_injective f (fun a b e=>
      hd (F.inj (congrArg Subtype.val e)))
    rw [Fintype.card_fin,A.quartet R] at h
    omega
  exact (show ∀ u v:Bool, (¬u=v) → u=(!v) by decide) _ _ hm


end Grid
end LastForty

end Oda.Concrete.Smooth
