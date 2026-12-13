import P100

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

/- (135) applies to either color as the other end is read in its own
coordinate system. No hypothesis on the top colors is needed. -/
omit [Fintype I] in
theorem opposite_low (hx : S.LowSite z i (!β) x) (hz : F.zi x≤0)
    (hy : F.yi x≤F.zi x*(b+d-1)) : F.xi x≤0 := by
  by_contra! pos
  have hd : F.D x := ⟨hz,pos,hy⟩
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
  have he := congrArg G (F.expand ((Zone.shelf hx).trans (F.origin A).symm))
  simp only [map_add,map_zsmul] at he
  simp only [zsmul_eq_mul,Int.cast_id] at he
  have h₃ : G x<G (X (F.l 1)) := (A.clean _).site (F.b1.symm ▸ hx)
  rw [F.p1,map_add] at h₃
  linarith only [he,h₃,le_mul_of_one_le_left hp.le hd.2.1,
    mul_le_mul_of_nonpos_right hd.2.2 hq.le,
    mul_nonneg_of_nonpos_of_nonpos hd.1 (lt_of_not_ge ht).le]

variable [Fintype α] (R : S.Outside z i)
include R

variable {δ : Bool} (p : F.Extreme δ) (K : F.Oriented z p)
include K

omit A R [Fintype I] [Fintype α] in
theorem top_pair (hx : S.LowSite z i δ x) (hz : 1≤F.zi x) :
    F.Vtop p x ∨ (F.xi x≤0 ∧ F.yi x≤0) := by
  have h : (F.top p).zi x≤0 := (F.top_coords p x).1.trans_le (sub_nonpos.mpr hz)
  exact (K.2 _ hx h).imp_right (fun d=>(F.top_bad p d).2)

theorem V_site : ∃x,S.LowSite z i δ x ∧ F.Vtop p x :=
  (F.top p).exchange.W_site A R K.2

include p in
omit K in
theorem above : ∃x,S.LowSite z i δ x ∧ 1<F.zi x := by
  obtain ⟨x,hx,h⟩ := (F.top p).below A R
  exact ⟨x,hx,sub_neg.mp ((F.top_coords p x).1.symm.trans_lt h)⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
