import K123

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Awning
variable {H:ℤ} (R:S.Awning v w i j h k g H n c d')
include R
theorem lost_form (hz:S.Near z i j) (A:S.Tight z i j h m x) (W:S.Spring i h l k b)
    (hd:H+d'≤1) : H=2 ∧ n=1 ∧ d'= -1 ∧ 1≤c ∧ 1≤b ∧ 2≤b*c ∧ m=0 := by
  have hb := W.cost hz.high
  have h₁ := hz.high i;have h₂ := hz.high k;have h₃ := hz.high h
  have hb' := pos_of_mul_pos_left (show 0<b*S.D z k by omega) (show 0≤S.D z k by omega)
  have hm : m=0 := le_antisymm (A.low_y (R.transposed W hb')) A.min_pos
  subst m
  have hn:=R.pos;have ht:=R.tall;have hx:=R.swap.lift;have hc:=R.falling hz hd
  obtain ⟨u,y,Q,P,hu⟩ := R.base.reach_min A
  have hy : 1≤u := by
    obtain ⟨d,hd,hi,_,hh,hk⟩ := Q
    have := (S.sl_iff _).mp hd l
    rw [W.plane,hi,hh,hk] at this
    exact pos_of_mul_pos_right (show 0<b*u by omega) hb'.le
  have he := R.on_y P
  rw [mul_zero] at he
  have h₀ := mul_le_mul_of_nonpos_left (show 2≤y by omega) (show d'≤0 by omega)
  have hv : H=2 ∧ n=1 ∧ d'= -1 := by omega
  obtain ⟨rfl,rfl,rfl⟩ := hv
  refine ⟨rfl,rfl,rfl,hc,hb',?_,rfl⟩
  by_contra! hbc
  have hh : b=1 ∧ c=1 := by
    have := mul_le_mul_of_nonneg_right (show 1≤b by omega) (show 0≤c by omega)
    have := mul_le_mul_of_nonneg_left hc hb'.le
    omega
  have hd' := R.depth hz
  rw [hh.2,one_mul,neg_one_mul] at hd'
  rw [hh.1,one_mul] at hb
  omega
end Awning

end Oda.Concrete.Smooth

