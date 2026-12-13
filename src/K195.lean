import K194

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

theorem all_old (hz:S.Near z i j) (F:S.Final i j)
    (A:S.Tight z i j h m x) : S.Stroll i j h k x := by
  have hh:0≤S.sl h x := (S.sl_iff _).mp A.real.1 h
  rcases hh.eq_or_lt with h₀|h₀
  · exact M.stroll_at_zero hz F (flat_ray hz) A h₀.symm
  have H:¬S.Pos i j h k 1 2 0 0 := by
    intro P;have := A.lower P;omega
  by_cases G:S.Pos i j h k 1 1 0 0
  · obtain ⟨u,w,g,l,r,n,e,a,b,c,d',Q⟩ := M.gate G H
    by_cases hn:n=1
    · rcases Q.thin hn with B|B
      · exact B.old_positive_x hz F A h₀
      exact B.old_positive_y hz.switch F.swap A h₀
    rcases Q.long (by have := Q.length;omega) G with B|T
    · exact B.positive_ray hz A h₀
    exact T.diagonal_ray hz A h₀
  obtain ⟨g,c,d',u,w,T⟩:=M.triangle_of_missing G
  exact T.positive_ray hz F A h₀

end Board

end Oda.Concrete.Smooth

