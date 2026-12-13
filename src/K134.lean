import K133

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
variable (T:S.Triangle v y₁ y₂ i j g h k 1 c d')
include T
theorem old_zero (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z i j h m x)
    (hh:S.sl h x=0) : S.Stroll i j h k x := by
  obtain ⟨rfl,hk,hr⟩ := T.only_two hz A hh
  have P:=A.on_grid hh k
  rw [hk] at P
  by_cases hc:2≤c
  · apply A.exposed hh hk ((T.paired_one hc) le_rfl (by decide) (by decide))
    intro p q Q
    have := Q.nn; by_cases hx:p=0
    · have := T.lower Q (by decide);rw [hx,mul_zero] at this;omega
    omega
  have hg:=T.gain
  rcases (show c= -1 ∨ c=0 ∨ c=1 by omega) with rfl|rfl|rfl
  · exact False.elim (T.four_blocked F rfl rfl rfl)
  · apply A.exposed hh hk (T.third_end F P)
    intro p q Q
    have := T.lower Q (by decide);omega
  apply A.exposed hh hk (T.mixed_when_second hz P hr)
  intro p q Q
  have := T.lower Q (by decide);omega
end Triangle

end Oda.Concrete.Smooth

