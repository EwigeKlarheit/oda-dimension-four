import K28

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem negative (hz : S.Near z i j) (ha : a<0) :
    a= -1 ∧ 1≤b ∧ -1≤d' ∧
      (d'≤0 → 1≤c) ∧ (d'= -1 → r=0) ∧
      (d'= -1 → c=1 → 2≤b ∧ S.D z k+4≤S.D z h) := by
  have hu := B.coeff
  have hv := B.swap.coeff
  have hf := B.positive hz
  have hg := B.depth hz
  have hr := B.rate
  have hr' := le_mul_of_one_le_right hr (show 1≤b by omega)
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  rintro rfl₁ rfl₂
  rw [show a= -1 by omega,rfl₁,rfl₂] at hg
  by_cases hb : b=1
  · rw [hb] at hg;omega
  omega

theorem negative_x (hz : S.Near z i j) (ha : a<0) :
    (1≤d' ∧ S.Pos i j h k 1 2 0 1) ∨
    (d'≤0 ∧ 1≤c ∧ 1≤c+d' ∧ S.Pos i j h k 1 2 1 1) ∨
    (r=0 ∧ c=1 ∧ d'= -1 ∧ S.D z k+4≤S.D z h ∧ S.Pos i j h k 1 2 2 1) := by
  obtain ⟨he,hb,hd,hc,hr,hf⟩ := B.negative hz ha
  by_cases h₁ : 1≤d'
  · exact .inl ⟨h₁,(B.swap.unit_x (by omega) h₁).swap⟩
  have h₂ := hc (by omega)
  by_cases h₃ : 1≤c+d'
  · exact .inr (.inl ⟨by omega,h₂,h₃,B.strip_x he (by omega) hb (by rw [mul_one];omega)⟩)
  have h₄ : d'= -1 := by omega
  have h₅ : c=1 := by omega
  obtain ⟨h₆,h₇⟩ := hf h₄ h₅
  exact .inr (.inr ⟨hr h₄,h₅,h₄,h₇,B.strip_x he (by omega) h₆ (by omega)⟩)

end Bend

end Oda.Concrete.Smooth

