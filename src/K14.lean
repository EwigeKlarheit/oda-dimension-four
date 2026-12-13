import K13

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
variable (T : S.Triangle v y₁ y₂ i j g h k 1 c d')
include T

theorem big (hz : S.Near z i j) (hc : 2≤c) :
    S.PairedList i j h k ∧ S.Margin z i j h k := by
  have h₁ := hz.high h;have h₂ := hz.high k
  refine ⟨?_,(T.paired_one hc).margin (by omega) (by omega)⟩
  intro t s a b he hp
  have hn := hp.nn
  by_cases ha : a=0
  · subst a;exact (T.swap.axial_cover hp.swap he).swap
  exact ⟨1,0,T.paired_one hc,by omega,hn.2.2.2⟩
end Triangle

namespace Triangle
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 1)
include T

theorem same_mixed (hz : S.Near z i j) (hu : S.Cmp i j h k 1 1) :
    S.PairedList i j h k ∧ S.Margin z i j h k := by
  have h₁ := hz.high h;have h₂ := hz.high k
  refine ⟨?_,hu.margin (by omega) (by omega)⟩
  intro t s a b he hp
  have hn := hp.nn
  by_cases ha : a=0
  · subst a;exact (T.swap.axial_cover hp.swap he).swap
  by_cases hb : b=0
  · subst b;exact T.axial_cover hp he
  exact ⟨1,1,hu,by omega,by omega⟩

theorem two_tops (hz : S.Near z i j) (ha : S.climb h (fun r => r=g ∨ r=k))
    (hb : S.climb k (fun r => r=g ∨ r=h)) : S.PairedList i j h k ∧ S.Margin z i j h k := by
  apply T.same_mixed hz
  intro t s ht hs he
  apply T.base.mix (n:=2) (m:=1) (T.axis_two ha ht hs he)
    (T.swap.axis_two hb ht hs he).swap (by omega) (by omega) (by omega) <;> ring

end Triangle

end Oda.Concrete.Smooth

