import K17

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem unit_triangle (hz : S.Near z i j) (he : ¬ S.Pos i j h k 1 1 0 0) :
    S.PairedList i j h k ∧ S.Margin z i j h k := by
  obtain ⟨g,c,d',u,w,T⟩ := M.triangle_of_missing he
  by_cases hc : 2≤c
  · exact T.big hz hc
  by_cases hd : 2≤d'
  · obtain ⟨U,W⟩ := T.swap.big hz hd
    exact ⟨U.swap,W.swap⟩
  by_cases hcd : c≤0
  · have he : d'=1 := by
      by_contra! hn
      have := hz.high h;have := hz.high k
      linarith [T.summed hz,mul_nonpos_of_nonpos_of_nonneg hcd (show 0≤S.D z h by omega),
        mul_nonpos_of_nonpos_of_nonneg (show d'≤0 by omega) (show 0≤S.D z k by omega)]
    subst he
    obtain ⟨U,W⟩ := T.swap.nonpos hz hcd
    exact ⟨U.swap,W.swap⟩
  have he' : c=1 := by omega
  subst he'
  by_cases h : d'≤0
  · exact T.nonpos hz h
  have he'' : d'=1 := by omega
  subst he''
  exact T.ones hz

theorem simultaneous (hp : S.Pos i j h k 1 1 a b) :
    S.Pos i j h k 1 1 0 0 ∨ (S.Pos i j h k 1 1 1 0 ∧ 1≤a) ∨
      (S.Pos i j h k 1 1 0 1 ∧ 1≤b) := by
  by_cases h₀ : S.Pos i j h k 1 1 0 0
  · exact .inl h₀
  obtain ⟨g,c,d',u,w,T⟩ := M.triangle_of_missing h₀
  have hv := T.bound hp
  have ha := hp.nn.2.2.1;have hb := hp.nn.2.2.2
  rcases (show 0<c*a ∨ 0<d'*b by omega) with h₁|h₂
  · have hc := pos_of_mul_pos_left h₁ ha
    exact .inr (.inl ⟨T.one_cost zero_le_one zero_le_one (by omega),pos_of_mul_pos_right h₁ hc.le⟩)
  have hd := pos_of_mul_pos_left h₂ hb
  exact .inr (.inr ⟨(T.swap.one_cost zero_le_one zero_le_one (by omega)).swap,
    pos_of_mul_pos_right h₂ hd.le⟩)

end Board

end Oda.Concrete.Smooth

