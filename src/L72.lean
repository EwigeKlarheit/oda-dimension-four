import L71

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

theorem bar_at (hs:0≤s) (hs':s≤c): S.Pos i j h k 1 0 1 s:=by
  obtain ⟨x,hx,hi,hk,hh,hj⟩:=T.one_cost (t:=1) (s:=s) (by omega) hs (by omega)
  exact ⟨_,hx,hi,hj,hh,hk⟩

theorem low_stamp {p:R4} (H:S.InnerRim i j p) (hc:0<c)
    (he:S.pack p k-S.floors p k≤c*(S.pack p h-S.floors p h)):S.Stamp i j h k p:=by
  obtain ⟨x,xi,xj,xh,xk⟩:=T.frame.site 0 1 (S.floors p h) (S.floors p k)
  have A:S.Float i j p x:=by
    refine ⟨xi,xj,T.frame.real_strip (t:=1) (s:=0) (m:=0) (n:=c) ?_ ?_
      (clip0 xh).1 (clip0 xh).2 (by simpa using (clip0 xk).1) ?_ T.frame.unit ?_
      (T.bar_at le_rfl hc.le) ?_⟩
    · rw [val_reflect,H.sum,xi];norm_num
    · rw [val_reflect,H.tight,xj];norm_num
    · rw [val_reflect,val_reflect,xh,xk,Int.cast_zero,zero_add];exact he
    · simpa using T.frame.unit
    simpa using T.end_bar hc.le
  exact ⟨x,A,A.given xh,A.given xk⟩

end Triangle

end Oda.Concrete.Smooth

