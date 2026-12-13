import P153

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge36
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

/-- A unit edge in a true deck, read in a sheared lattice basis. The
support condition is lexicographic. Only integral sites are used. -/
structure Rope (A : Set L4) (H P Q : L4 →+ ℤ) (w y : L4) : Prop where
  base : w∈A
  tip : y∈A
  h : H y=H w+1
  p : P y=P w
  q : Q y=Q w
  outer : ∀ x∈A, Q x<Q w ∨ (Q x=Q w ∧ P x≤P w)
  low : ∃ x∈A, H x<H w
  high : ∃ x∈A, H y<H x
  down : ∀ x∈A, H x<H w → P w<P x ∧ Q x<Q w
  up : ∀ x∈A, H y<H x → P x<P y ∧ Q x<Q y

open LowChart

omit [Fintype I] in
theorem Rope.back (one : S.D z i=1) (M : Rope (S.zoneSites z i β) H P Q w y) :
    Rope (S.deck i (if β then 1 else 0)) (rev β H) (rev β P) (rev β Q)
      (LowChart.back z β w) (LowChart.back z β y) := by
  have e (R : L4 →+ ℤ) (x) := back_diff z β R x w
  have t (R : L4 →+ ℤ) (x) := back_diff z β R x y
  have d (R : L4 →+ ℤ) := e R (LowChart.back z β y)
  simp only [back_back] at d
  refine ⟨(zone_layer one _ _).mp M.base,(zone_layer one _ _).mp M.tip,
    by have := d H;have := M.h;omega,by have := d P;have := M.p;omega,
    by have := d Q;have := M.q;omega,?_,?_,?_,?_,?_⟩
  · intro x hx
    have := e P x;have := e Q x;have := M.outer _ ((layer_zone one _ _).mp hx);omega
  · obtain ⟨x,hx,hg⟩ := M.low
    have g := e H (LowChart.back z β x)
    rw [back_back] at g
    exact ⟨_,(zone_layer one _ _).mp hx,by omega⟩
  · obtain ⟨x,hx,hg⟩ := M.high
    have g := t H (LowChart.back z β x)
    rw [back_back] at g
    exact ⟨_,(zone_layer one _ _).mp hx,by omega⟩
  · intro x hx h
    have := e H x;have := e P x;have := e Q x
    have := M.down _ ((layer_zone one _ _).mp hx) (by omega);omega
  intro x hx h
  have := t H x;have := t P x;have := t Q x
  have := M.up _ ((layer_zone one _ _).mp hx) (by omega);omega

omit [Fintype I] in
theorem Rope.thick (M : Rope A H P Q w y) : Edge35.Rope A H (2 • P) (2 • Q) w y := by
  refine ⟨M.base,M.tip,M.h,?_,?_,?_,M.low,M.high,?_,?_⟩
  · rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,M.p]
  · rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,M.q]
  · intro x hx
    simp only [AddMonoidHom.add_apply,two_smul]
    have := M.outer _ hx
    omega
  · intro x hx h
    simp only [AddMonoidHom.add_apply,two_smul]
    have := M.down _ hx h
    omega
  intro x hx h
  simp only [AddMonoidHom.add_apply,two_smul]
  have := M.up _ hx h
  omega

end Edge36

end Oda.Concrete.Smooth
