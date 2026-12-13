import K134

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
variable (T:S.Triangle v y₁ y₂ i j g h k 2 c d')
include T
theorem diagonal_zero (A:S.Tight z i j h m x)
    (hh:S.sl h x=0) : False := by
  have hq:=T.bound (A.on_grid hh k)
  rw [mul_zero] at hq
  have hd:=pos_of_mul_pos_left (show 0<d'*S.sl k x by omega) ((S.sl_iff _).mp A.real.1 k)
  have Q : S.Pos i j h k 2 1 0 1 := (T.swap.one_cost (by decide) (by decide) (by omega)).swap
  have hk := (A.fixed (T.swap.one_cost (t:=1) (s:=2) (by decide) (by decide)
    (by omega)).swap hh.ge).2
  have hm := le_antisymm (A.low_y Q) A.min_pos
  subst m
  obtain ⟨u,t,P,R,hu⟩ := T.base.reach_min A
  have hp := T.bound P
  rw [mul_zero] at hp
  have hu' := pos_of_mul_pos_right (show 0<d'*u by omega) hd.le
  obtain ⟨x,hi,hj,hx,hk'⟩ := T.base.site 1 2 0 2
  have hg : 0 < S.sl g x := by rw [T.plane,hi,hj,hx,hk',mul_zero];omega
  obtain ⟨y,hy,_,_,hyh,hyk⟩ := R
  have he : S.Pos i j h k 1 2 0 2 := by
    refine ⟨x,T.base.swap.roll.high_strict hk' hx ?_ hy (by omega) hyh,hi,hj,hx,hk'⟩
    intro e he
    rcases T.brim he.swap with rfl|rfl|rfl <;> omega
  have := (A.fixed he hh.ge).2
  omega
end Triangle

end Oda.Concrete.Smooth

