import K191

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r 1 0 (r-1) 0)
include B
theorem trapezoid_block (F:S.Final i j) (hr:2≤r) (A:S.Tight z j i h m x) : False := by
  have hh:2≤S.sl h x := by
    have := (B.lower (pos_of_plank h k A.real).switch).2
    rw [sub_self,show (2:ℤ)-1=1 by decide,mul_one,zero_mul] at this
    by_contra! H
    have := mul_le_mul_of_nonneg_left (show S.sl h x≤1 by omega) (show 0≤r-1 by omega)
    omega
  exact A.excl (B.bad_y hr rfl rfl).switch (B.trapezoid_lift F hr).switch
    (by have := A.room;omega) (by decide)
end Bend

end Oda.Concrete.Smooth

