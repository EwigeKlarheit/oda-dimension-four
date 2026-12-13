import L74

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

structure Blank (S:Smooth V I) (v:V) (i j h k:I) : Prop where
  frame : S.Board v i j h k
  x : S.Pos i j h k 1 0 1 0
  y : S.Pos i j h k 1 0 0 1
  gap : ¬S.Pos i j h k 1 0 1 1

namespace Board
variable (M : S.Board v i j h k)
include M

theorem contract_k (hk:¬S.Pos i j h k 1 0 0 1):
    ∃g c d' y₁ y₂,S.Triangle v y₁ y₂ i k g h j 1 c d' :=
  M.roll.diagonal.triangle_of_missing (fun P=>hk P.diagonal.roll_back)

end Board

end Oda.Concrete.Smooth

