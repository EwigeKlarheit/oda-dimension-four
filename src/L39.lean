import L38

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
theorem edgeAt.turn (E:S.edgeAt i j t s h m) : S.edgeAt j i s t h m:=by
  obtain ⟨x,⟨hx,xi,xj⟩,y,⟨hy,yi,yj⟩,hn,hh,hk⟩:=E
  exact ⟨x,⟨hx,xj,xi⟩,y,⟨hy,yj,yi⟩,hn,hh,hk⟩
namespace Board
variable (M : S.Board v i j h k)
include M

theorem tender_i {q:I→ℤ} (hp:0<q h) :
    (∃m≤q h,S.edgeAt i j 1 0 h m) ∨ (∀y∈S.plank i j 1 0,S.sl k y=0) :=by
  by_cases h₁:S.Pos i j h k 1 0 0 1
  · exact .inl ⟨0,hp.le,(row_chord M.unit.switch h₁.switch).turn⟩
  obtain ⟨l,c,d',u,w,T⟩:=M.roll.diagonal.triangle_of_missing
    (fun h=>h₁ h.diagonal.roll_back)
  by_cases hc:1≤c
  · exact .inl ⟨1,by omega,(row_chord
      (T.one_cost (t:=1) (s:=0) (by omega) (by omega) (by omega)).diagonal.roll_back.switch
      (T.one_cost (t:=1) (s:=1) (by omega) (by omega) (by omega)).diagonal.roll_back.switch).turn⟩
  right;intro x hx
  have hh:=(S.sl_iff x).mp hx.1
  have H:=hh l
  rw [T.plane,hx.2.1,hx.2.2,mul_zero] at H
  linarith only [H,hh k,mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) (hh h)]

end Board

end Oda.Concrete.Smooth

