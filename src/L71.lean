import L70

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
theorem clip0 {p:R4} (hl:S.sl l x=S.floors p l):
    ((0:ℤ):ℝ) ≤ S.val (p-embed x) l ∧ S.val (p-embed x) l ≤ ((1:ℤ):ℝ):=by
  rw [val_reflect,hl,Int.cast_zero,Int.cast_one]
  unfold floors
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one (S.pack p l)]⟩

namespace Board
variable (M : S.Board v i j h k)
include M

theorem square_stamp {p:R4} (H:S.InnerRim i j p) (X:S.Pos i j h k 1 0 1 0)
    (Y:S.Pos i j h k 1 0 0 1) (Z:S.Pos i j h k 1 0 1 1): S.Stamp i j h k p :=by
  obtain ⟨x,xi,xj,xh,xk⟩:=M.site 0 1 (S.floors p h) (S.floors p k)
  have A:S.Float i j p x:=by
    refine ⟨xi,xj,M.rectangle (t:=1) (s:=0) ?_ ?_ (clip0 xh).1 (clip0 xh).2
      (clip0 xk).1 (clip0 xk).2 ?_⟩
    · rw [val_reflect,H.sum,xi];norm_num
    · rw [val_reflect,H.tight,xj];norm_num
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact M.unit
    · exact Y
    · exact X
    exact Z
  exact ⟨x,A,A.given xh,A.given xk⟩

end Board

end Oda.Concrete.Smooth

