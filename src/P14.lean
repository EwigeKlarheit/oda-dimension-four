import P13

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
variable (F : Square S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem origin : S.sl i o=0 := by rw [←F.p0]; exact (A.hit _).fit.1

omit [Fintype I] in
theorem strict (j k : Fin 8) (hne : j≠k) :
    N (F.l j) (X (F.l k)) < N (F.l j) (X (F.l j)) := A.below (F.inj.ne hne.symm)

omit [Fintype I] in
theorem true_site (j : Fin 8) (h : B (F.l j) = β) (hx : S.LowSite z i β x) :
    N (F.l j) x < N (F.l j) (X (F.l j)) := (A.clean _).site (h.symm ▸ hx)

omit [Fintype I] in
theorem tests (hx : S.LowSite z i β x) (hk : 1≤F.zi x) (hj : d<F.ji x) :
    ∃ t : Test a b c d (F.zi x) (F.ui x) (F.ti x),
      Upper t.h t.l t.s (-c) a 0 ∧ Upper t.h t.l t.s (d-c) (a-b) 0 ∧
      ∀ y, S.LowSite z i β y →
        Lower t.u t.v t.f (F.ui y) (F.ti y) (F.zi y) ∧
        Upper t.h t.l t.s (F.ui y) (F.ti y) (F.zi y) := by
  let L := N (F.l 5)
  let U := N (F.l 7)
  have h₁ := F.strict A 5 4 (by decide)
  have h₂ := F.strict A 5 7 (by decide)
  have h₃ := F.strict A 7 6 (by decide)
  have h₄ := F.strict A 7 5 (by decide)
  have h₅ := F.strict A 5 1 (by decide)
  have h₆ := F.strict A 7 1 (by decide)
  have h₇ := F.strict A 7 2 (by decide)
  have h₈ := F.strict A 7 3 (by decide)
  simp only [F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,map_add,map_zsmul]
    at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [zsmul_eq_mul,Int.cast_id] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have eq (R : L4 →+ ℤ) : d*F.diag R-b*F.side R=R e ∧
      -c*F.diag R+a*F.side R=R r := by
    unfold diag side
    constructor
    · linear_combination R e * F.det.det
    linear_combination R r * F.det.det
  have both (y : L4) (hy : S.LowSite z i β y) :
      Lower (F.diag L) (-F.side L) (L s) (F.ui y) (F.ti y) (F.zi y) ∧
      Upper (F.diag U) (F.side U) (U s) (F.ui y) (F.ti y) (F.zi y) := by
    have ll := F.true_site A 5 F.b5 hy
    have uu := F.true_site A 7 F.b7 hy
    simp only [F.p5,F.p7,map_add,map_zsmul] at ll uu
    simp only [zsmul_eq_mul,Int.cast_id] at ll uu
    have ht := (Zone.shelf hy).trans (F.origin A).symm
    constructor
    · unfold Lower L diag side
      have ee := F.eval L ht
      unfold diag side L at ee
      linarith only [ee,ll]
    unfold Upper U diag side
    have ee := F.eval U ht
    unfold diag side U at ee
    linarith only [ee,uu]
  obtain ⟨hl,hu⟩ := both x hx
  have above : 0 < F.ui x - 1 + (d-1)*(F.zi x-1) := by
    unfold ji at hj
    linarith only [hj]
  have h9 := (eq L).1
  have h10 := (eq U).1
  have h11 := (eq U).2
  unfold diag side L at h9
  unfold diag side U at h10 h11
  refine ⟨⟨F.det,hk,above,F.diag L,-F.side L,L s,F.diag U,F.side U,U s,
    ?_,?_,?_,?_,hl,hu,?_,?_⟩,?_,?_,both⟩
  · unfold diag L;linarith only [h₁]
  · unfold side L;linarith only [h₂]
  · unfold diag U;linarith only [h₃]
  · unfold side U;linarith only [h₄]
  · unfold Lower diag side L;linarith only [h₅,h9]
  · unfold Upper diag side U;linarith only [h₆,h10]
  · dsimp only; unfold Upper diag side U;linarith only [h₇,h11]
  · dsimp only; unfold Upper diag side U;linarith only [h₈,h10,h11]

end Square
end LastForty

end Oda.Concrete.Smooth
