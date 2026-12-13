import P17

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}
namespace Square
variable (F : Square S i B X β o e r s H P Q 1 1 1 2)
variable (A : S.Team z i B N T X)
include A F

variable [Fintype α] (R : S.Outside z i)
include R

theorem rise : Double X H (H o) := by
  have he : Function.Surjective F.l := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨F.inj,by rw [Fintype.card_fin,A.card R]⟩ |>.2
  refine ⟨?_,⟨F.l 0,by rw [F.p0]⟩,F.l 4,by rw [F.p4,map_add,F.axes.ng]⟩
  intro l
  obtain ⟨j,rfl⟩ := he l
  have hh : H (2*r)=0 := by
    rw [show (2:L4) * r = r+r by rw [two_mul],map_add,F.axes.nf,add_zero]
  fin_cases j <;> simp [hh,F.p0,F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,
    F.axes.ne,F.axes.nf,F.axes.ng]

theorem true_01 (W : F.Band z) (U : F.Reach z 2)
    (hw : S.LowSite z i β (o+e-r-r-s)) (b₁ : B (F.l 1)=(!β)) (b₂ : B (F.l 2)=(!β)) :
    S.LowSite z i β (o+r) := by
  obtain ⟨x,hx,fit⟩ := A.opposite_fit R (a:=F.l 2) (b:=F.l 1)
    (F.inj.ne (by decide)) (b₁.trans b₂.symm)
  rw [b₂,Bool.not_not] at hx
  have h := A.fit_low R (F.rise A R) (show H (X (F.l 2))=H o by
    rw [F.p2,map_add,F.axes.nf,add_zero]) fit
  have hz : F.zi x≤0 := sub_nonpos.mpr h
  rcases W _ hx hz with h₁|h₂
  · rw [F.first A hw hx h₁] at hx;exact hx
  have h₃ := fit.2 (F.l 1) (F.inj.ne (by decide))
  rw [←(A.hit _).eq,F.p1] at h₃
  rcases hz.eq_or_lt with eq|lt
  · obtain ⟨p,q⟩ := F.lower_edge A U hx h₂
    have hh := F.expand (fit.1.trans (F.origin A).symm)
    rw [eq,zero_mul] at q
    rw [p,q,eq,zero_smul,zero_smul,one_smul,add_zero,add_zero] at hh
    rw [hh] at h₃;exact h₃.false.elim
  rw [F.minus A W U hx lt] at h₃
  have a₁ := F.strict A 1 3 (by decide)
  have a₂ := F.strict A 1 4 (by decide)
  have a₃ := F.strict A 1 7 (by decide)
  simp only [F.p1,F.p3,F.p4,F.p7,map_add,map_sub,map_zsmul] at a₁ a₂ a₃ h₃
  simp only [zsmul_eq_mul,Int.cast_id] at a₃
  omega

omit [Fintype I] [Fintype α] A R in
theorem five : FiveSites B X β o e r s := by
  refine ⟨F.l 0,F.l 3,F.l 5,F.l 7,F.l 4,F.b0,F.b3,F.b5,F.b7,F.p0,F.p3,?_,?_,F.p4,
    F.inj.ne (by decide),F.inj.ne (by decide),F.inj.ne (by decide),F.inj.ne (by decide)⟩
  · rw [F.p5,one_smul,one_smul];abel
  rw [F.p7,one_smul,one_smul,show (2:ℤ)=1+1 by decide,add_smul,one_smul]
  abel

end Square
end LastForty

end Oda.Concrete.Smooth
