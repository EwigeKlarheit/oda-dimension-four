import K143

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def FlatRay (S:Smooth V I) (z:L4) (i j:I) := ∀ {v w:V} {h k g:I} {c d' m:ℤ} {x:L4},
    S.FlatTop v w i j h k g c d' → S.Tight z i j h m x → S.sl h x=0 → S.Stroll i j h k x

theorem Board.stroll_at_zero (M:S.Board v i j h k) (hz:S.Near z i j)
    (F:S.Final i j) (D:S.FlatRay z i j) (A:S.Tight z i j h m x)
    (hh:S.sl h x=0) : S.Stroll i j h k x := by
  by_cases H:S.Pos i j h k 1 2 0 0
  · exact M.stroll_zero hz A hh (A.fixed H hh.ge).2
  by_cases G:S.Pos i j h k 1 1 0 0
  · obtain ⟨u,w,g,l,r,n,e,a,b,c,d',Q⟩ := M.gate G H
    by_cases hn:n=1
    · rcases Q.thin hn with B|B
      · exact B.old_x hz A hh
      exact B.old_y hz.switch A hh
    rcases Q.long (by have := Q.length;omega) G with B|T
    · exact D B A hh
    exact False.elim (T.diagonal_zero A hh)
  obtain ⟨g,c,d',u,w,T⟩:=M.triangle_of_missing G
  exact T.old_zero hz F A hh

end Oda.Concrete.Smooth

