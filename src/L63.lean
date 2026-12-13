import L62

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

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i k g h j 1 c d')
include T

theorem cut_limit (hc:0<c) (U:S.Shelter v w i j h k l n a b e)
    (bad:¬ S.Pos i j h k 1 0 2 0) (bad':¬ S.Pos i j h k 1 0 2 1) :
    n=1 ∧ a=0 ∧ e=0 ∧ S.Pos i j l k 1 1 0 0 :=by
  obtain ⟨hn,ha⟩:=T.cut_unit hc U bad
  subst n a
  obtain ⟨X,Y⟩:=U.top.vertical_pair (U.top_long T.elbow rfl) (by omega)
  refine ⟨rfl,rfl,?_,Y⟩
  have h₁:=U.lower (T.end_bar hc.le)
  have he:0≤e:=by
    by_contra! hh
    linarith only [h₁,mul_neg_of_neg_of_pos hh hc]
  by_contra he'
  obtain ⟨x,hx,xi,xk,xh,xj⟩:=T.one_cost (t:=1) (s:=1) (by omega) (by omega) (by omega)
  exact bad' (T.frame.along_h ⟨x,hx,xi,xj,xh,xk⟩ (U.upper X) (by omega) (by linarith only [show 1≤e by omega]))

end Triangle

end Oda.Concrete.Smooth

