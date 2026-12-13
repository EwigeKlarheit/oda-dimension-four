import K9

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace TriCap
variable (U : S.TriCap i j g h k l a b)
include U

omit [Fintype I] in
theorem switch : S.TriCap j i g h k l a b := ⟨U.east,U.north,U.wall⟩

omit [Fintype I] in
theorem depth (z : L4) : S.D z l=2-S.D z h+b*S.D z k+a*S.D z g := by
  have he := U.wall (z-0)
  simp only [sl_sub] at he
  linear_combination he + U.wall 0

theorem east_step : S.Pos i g h k 0 1 (1+a) 0 := by
  obtain ⟨w,N,_⟩ := U.north
  obtain ⟨x,hx,hg,hl,hi,hk⟩ := N.diagonal.unit
  rw [U.wall,hg,hk,mul_one,mul_zero] at hl
  exact ⟨x,hx,hi,hg,by omega,hk⟩

theorem side_step : S.Pos i g h k 0 0 (1+b) 1 := by
  obtain ⟨w,N,_⟩ := U.north
  obtain ⟨x,hx,hk,hl,hi,hg⟩ := N.swap.diagonal.unit
  rw [U.wall,hg,hk,mul_zero,mul_one] at hl
  exact ⟨x,hx,hi,hg,by omega,hk⟩

theorem gain : -1 ≤ b := by have := U.side_step.nn;omega

end TriCap

end Oda.Concrete.Smooth

