import L73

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

theorem high_stamp {p:R4} (H:S.InnerRim i j p) (hc:0<c)
    (Y:S.Pos i j h k 1 0 2 1) (he:¬S.pack p k-S.floors p k≤c*(S.pack p h-S.floors p h)):
    S.Stamp i j h k p:=by
  have Hx:S.adjusted i j p h=S.floors p h-1:=if_neg (T.off_stamp H he)
  obtain ⟨x,xi,xj,xh,xk⟩:=T.frame.site 0 1 (S.adjusted i j p h) (S.floors p k)
  have hf:0≤S.pack p h-S.floors p h:=sub_nonneg.mpr (Int.floor_le _)
  have hg:(1:ℝ)≤c:=by exact_mod_cast (show 1≤c by omega)
  have A:S.Float i j p x:=by
    refine ⟨xi,xj,T.frame.offset_triangle (t:=1) (s:=0) ?_ ?_ ?_ ?_ ?_
      (T.bar_at le_rfl hc.le) (T.bar_at (by decide) (by omega)) Y⟩
    · rw [val_reflect,H.sum,xi];norm_num
    · rw [val_reflect,H.tight,xj];norm_num
    · rw [val_reflect,xh,Hx];push_cast;linarith only [hf]
    · simpa using (clip0 xk).2
    rw [val_reflect,val_reflect,xh,Hx,xk];push_cast
    linarith only [not_le.mp he,mul_le_mul_of_nonneg_right hg hf]
  exact ⟨x,A,xh,A.given xk⟩

theorem contracted_stamp {p:R4} (R:S.Outside z i) (ht:S.Tall i)
    (H:S.InnerRim i j p) (hn:¬S.Receive i j p): S.Stamp i j h k p:=by
  have hc:0<c:=lt_of_not_ge (fun hd=>hn (T.collapsed_case R ht H hd))
  by_cases he:S.pack p k-S.floors p k≤c*(S.pack p h-S.floors p h)
  · exact T.low_stamp H hc he
  refine T.high_stamp H hc ?_ he
  by_contra hy
  exact hn (T.cut_covered H hc (T.wide_end hc hy) hy)

end Triangle

end Oda.Concrete.Smooth

