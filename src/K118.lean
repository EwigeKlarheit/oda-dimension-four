import K117

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem shelf_sum (S:Smooth V I) (z:L4) : S.LevelShelf z := by
  intro v u i j h k g c d' hz F hc hd
  obtain ⟨w,l,H,n,a,b,R⟩ := F.shelf
  by_cases hb:H+b≤1
  · exact R.solo hz hc hd hb
  by_cases ha:H+a≤1
  · exact (R.swap.solo hz hd hc ha).swap
  exact SumHit.units (R.obtain_unit (by omega) hc).switch
    ((R.swap.obtain_unit (by omega) hd).swap.switch)

theorem Board.all_inserted (M:S.Board v i j h k) (hz:S.Near z i j) :
    S.NewRay z i j h k :=
  M.inserted hz (corner_sum S z) (shelf_sum S z)

end Oda.Concrete.Smooth

