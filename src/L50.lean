import L49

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
variable (T:S.Triangle v y₁ y₂ h k g i j 1 c d')
include T

theorem outer_choice {d:R4} {u:ℝ} (hu:0≤u) (hi:S.normal i d=0) (hj:0<S.normal j d)
    (R:S.Outside z i) (H:S.OuterRim i j (embed z+u • d)):
    ∃t:ℝ,0≤t ∧ ∃x∈S.plank i j 1 0,embed z+t • d-embed x∈hull V :=by
  by_cases good:1+c ≤ S.floors (embed z+u • d) h+S.floors (embed z+u • d) k+S.floors (embed z+u • d) g
  · exact ⟨u,hu,T.collect H.sum H.tight.ge (by rw [H.tight];norm_num)
      (H.inside _ T.base.roll.rotate.flank) (H.inside _ T.base.roll.rotate.rotate.flank)
      (H.inside _ T.east.roll.rotate.flank) good⟩
  exact T.slide hu hi hj R H good

end Triangle

end Oda.Concrete.Smooth

