import K169

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k 1 c d')
include T
theorem positive_ray (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z i j h m x)
    (hh:1≤S.sl h x) : S.Stroll i j h k x := by
  have hd:d'≤1 := by
    by_contra! he
    have := A.lower (T.swap.paired_one he (t:=1) (s:=2) le_rfl (by decide) (by decide)).swap
    omega
  by_cases hc:2≤c
  · obtain ⟨hx,hy⟩:=A.fixed (T.paired_one hc (t:=1) (s:=2) le_rfl (by decide) (by decide)) hh
    have H:¬S.Pos i j h k 1 1 0 0:=by
      intro Q;have:=T.bound Q
      rw [mul_zero,mul_zero] at this;omega
    exact T.unit_ray hz (by decide) (T.base.unit_triangle hz H).1 A hx hy
  by_cases hd':d'=1
  · subst d';exact (T.far_pair hz (by omega) A hh).elim
  have he:c=1 := by
    by_contra! he
    linarith [T.summed hz,mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega)
      (show 0≤S.D z h by have := hz.high h;omega),
      mul_nonpos_of_nonpos_of_nonneg (show d'≤0 by omega)
      (show 0≤S.D z k by have := hz.high k;omega)]
  have hv:=T.swap.gain
  subst c
  rcases (show d'= -1 ∨ d'=0 by omega) with rfl|rfl
  · exact (T.swap.four_blocked F rfl rfl rfl).elim
  have ht:=T.lower (pos_of_plank h k A.real) (by decide)
  rw [one_mul,zero_mul] at ht
  exact (T.far_test F A (by omega)).elim
end Triangle

end Oda.Concrete.Smooth

