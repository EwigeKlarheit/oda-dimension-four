import L61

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

theorem Board.vertical_pair (M:S.Board v i j h k) (Q:S.Pos i j h k n 0 0 0)
    (hn:2≤n): S.Pos i j h k 1 0 0 1 ∧ S.Pos i j h k 1 1 0 0:=by
  constructor
  · by_contra H
    obtain ⟨_,_,_,_,_,T⟩:=M.roll.diagonal.triangle_of_missing (fun h=>H h.diagonal.roll_back)
    have :=T.bound Q.roll_back.diagonal;linarith
  by_contra H
  obtain ⟨_,_,_,_,_,T⟩:=M.triangle_of_missing H
  have :=T.bound Q;linarith

theorem Shelter.top_long (U:S.Shelter v w i j h k l n a b e)
    (Q:S.Pos i j h k t 0 n 0) (ha:a=0):
    S.Pos i j l k t 0 0 0:=by
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=Q
  exact ⟨_,hx,xi,xj,by rw [U.eq,ha,xj,xh,xk];ring,xk⟩

end Oda.Concrete.Smooth

