import K189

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
variable (B:S.Bend v w i j h k g l r 1 0 (r-1) 0)
include B
theorem trapezoid_lift (F:S.Final i j) (hr:2≤r) : S.Pos i j h k 2 1 2 1 := by
  obtain ⟨f,A,C,E,R,fi,fj,fg,fk,fl,fh,ha,W,H⟩:=B.paired_board
  obtain ⟨h₁,h₂,h₃⟩:=B.trapezoid_size fi fj fg fk fl fh W
  have h₄:=B.terminal_width F fh W H
  have hw:3≤A+C+E+R*2 := by
    by_cases ht:A≤R
    · omega
    have := mul_nonpos_of_nonpos_of_nonneg (show C≤0 by omega) (show 0≤r-2 by omega)
    linarith only [h₁,h₃,this,show A+2*C≤R by omega]
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 2 1 2 1
  have hl:S.sl l x=1 := by rw [B.side,hi,hh];ring
  have hg:S.sl g x=r-2 := by rw [B.end_formula,hj,hl,hh];ring
  have hf:0<S.sl f x := by
    have := W x;rw [hk,hj,hl,hh,mul_one,mul_one] at this;omega
  refine ⟨x,B.inner_lid.high (R:=fun e=>e=g ∧ r=2) hh (by omega) (by omega)
    (by omega) (by omega) ?_ ?_,hi,hj,hh,hk⟩
  · intro e he
    rcases H e he with rfl|rfl|rfl|rfl <;> try omega
    exact ⟨by omega,fun _=>⟨rfl,by omega⟩⟩
  obtain ⟨y,hy,yi,yj,yh,yk⟩:=B.bad_y hr rfl rfl
  have yl:S.sl l y=1 := by rw [B.side,yi,yh];ring
  exact ⟨y,hy,yh.ge,fun e eq=>by rw [eq.1,B.end_formula,yj,yl,yh,eq.2];decide⟩
end Bend

end Oda.Concrete.Smooth

