import P76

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


theorem W_site (W : F.Band z) :
    ∃ x, S.LowSite z i β x ∧ F.W x := by
  obtain ⟨x,hx,fit⟩ := A.opposite_fit R (a:=F.l 2) (b:=F.l 1)
    (F.inj.ne (by decide)) (F.b1.trans F.b2.symm)
  rw [F.b2,Bool.not_not] at hx
  have h := A.fit_low R (F.rise A R) (show H (X (F.l 2))=H o by
    rw [F.p2,map_add,F.axes.nf,add_zero]) fit
  rcases W _ hx (sub_nonpos.mpr h) with hp|hd
  · exact ⟨x,hx,hp⟩
  have h₃ := fit.2 (F.l 1) (F.inj.ne (by decide))
  rw [←(A.hit _).eq] at h₃
  let G := N (F.l 1)
  have eq (u : Fin 8) (hu : 1≠u) : G (X (F.l u)) < G (X (F.l 1)) := F.strict A 1 u hu
  have p := eq 0 (by decide)
  have q := eq 3 (by decide)
  have l := eq 5 (by decide)
  simp only [F.p0,F.p1,F.p3,F.p5,map_add,map_zsmul] at p q l
  simp only [zsmul_eq_mul,Int.cast_id] at l
  have hp : 0<G e := by linarith only [p]
  have hq : G r<0 := by linarith only [q]
  have ht : 0≤G s+(b+d-1)*G r → False := by
    intro h
    linarith only [l,h,le_mul_of_one_le_left hp.le F.det.A,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr F.det.D) hq.le]
  have he := congrArg G (F.expand (fit.1.trans (F.origin A).symm))
  simp only [map_add,map_zsmul] at he
  simp only [zsmul_eq_mul,Int.cast_id] at he
  change G x<G (X (F.l 1)) at h₃
  rw [F.p1,map_add] at h₃
  linarith only [he,h₃,le_mul_of_one_le_left hp.le hd.2.1,
    mul_le_mul_of_nonpos_right hd.2.2 hq.le,
    mul_nonneg_of_nonpos_of_nonpos hd.1 (lt_of_not_ge ht).le]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
