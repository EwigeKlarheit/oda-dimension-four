import K132

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k 1 1 1)
include T
theorem mixed_when_second (hz:S.Near z i j) (P:S.Pos i j h k 1 2 0 2)
    (hr:S.climb k (fun r=>r=g ∨ r=h)) : S.Pos i j h k 1 2 1 1 := by
  by_cases H:S.climb h (fun r=>r=g ∨ r=k)
  · exact T.base.mix (n:=2) (m:=1)
      (T.axis_two H (t:=1) (s:=2) le_rfl (by decide) (by decide)) P
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases U:S.Cmp i j h k 1 1
  · exact U le_rfl (by decide) (by decide)
  exact False.elim ((T.exception_three hz U H).2.1 hr)
end Triangle

end Oda.Concrete.Smooth

