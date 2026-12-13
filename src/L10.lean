import L9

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

omit [Fintype I] in
theorem Pos.roll_back (Q:S.Pos i j h k t s a b) : S.Pos h k i j a b t s := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=Q
  exact ⟨x,hx,hh,hk,hi,hj⟩
namespace Board
variable (M : S.Board v i j h k)
include M

omit M [Fintype I] in
theorem row_chord (X:S.Pos i j h k 0 t m 0) (Y:S.Pos i j h k 0 t m 1) :
    S.edgeAt i j 0 t h m := by
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=X
  obtain ⟨y,hy,yi,yj,yh,yk⟩:=Y
  exact ⟨x,⟨hx,xi,xj⟩,y,⟨hy,yi,yj⟩,fun e=>by subst y;omega,xh,yh⟩

theorem ground :
    S.Pos i j h k 0 0 0 0 ∧ ∃m≤1,S.edgeAt i j 0 0 h m :=
  ⟨M.at_corner,0,by omega,row_chord M.at_corner M.swap.diagonal.unit.diagonal.swap⟩

theorem shelf_chord (hc:S.climb j (fun e=>e=i)) :
    S.Pos i j h k 0 1 0 0 ∧ ∃m≤1,S.edgeAt i j 0 1 h m := by
  have Q:=M.switch.unit.switch
  refine ⟨Q,?_⟩
  by_cases h₁:S.Pos i j h k 0 1 0 1
  · exact ⟨0,by omega,row_chord Q h₁⟩
  obtain ⟨l,c,d',u,w,T⟩:=M.switch.roll.diagonal.triangle_of_missing
    (fun h=>h₁ h.diagonal.roll_back.switch)
  obtain ⟨x,hx,hj,he⟩:=hc
  have hh:=(S.sl_iff x).mp hx
  have hc:1≤c:=by
    by_contra! hn
    have H:=hh l
    rw [T.plane,he _ rfl,mul_zero] at H
    linarith only [H,hj,hh k,mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) (hh h)]
  refine ⟨1,by omega,row_chord (k:=k) ?_ ?_⟩
  · exact (T.one_cost (t:=1) (s:=0) (by omega) (by omega) (by omega)).diagonal.roll_back.switch
  exact (T.one_cost (t:=1) (s:=1) (by omega) (by omega) (by omega)).diagonal.roll_back.switch

end Board

end Oda.Concrete.Smooth

