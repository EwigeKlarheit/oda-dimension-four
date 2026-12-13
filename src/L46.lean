import L45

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

theorem low_band {p:R4} (hi:S.val p i=0) (hj:0≤S.val p j) (hj':S.val p j≤1)
    (hh:0≤S.val p h) (hk:0≤S.val p k) (hs:S.val p h+S.val p k≤1+d'*S.val p j):
    p∈hull V:=by
  refine (S.val_hull _).mpr ?_
  intro l
  let f (n):ℝ:=S.speed v (S.row l) n
  let a:ℝ:=S.level l v
  have ok (s x y:ℤ) (Q:S.Pos h k i j x y 0 s):
      0≤a+f j*s+f h*x+f k*y:=by
    have hn:= (T.base.support _ _ _ _).mp Q l
    rw [mul_zero,add_zero] at hn
    have hh:0≤S.level l v+S.speed v (S.row l) j*s+S.speed v (S.row l) h*x+
        S.speed v (S.row l) k*y:=by linarith only [hn]
    unfold a f;exact_mod_cast hh
  have hi₀:=ok _ _ _ T.base.at_corner
  have hi₁:=ok _ _ _ T.base.roll.switch.unit.switch.roll_back
  have hh₀:=ok _ _ _ T.base.unit
  have hk₀:=ok _ _ _ T.base.switch.unit.switch
  have hh₁:=ok _ _ _ T.swap.switch.north_unit.switch.swap
  have hk₁:=ok _ _ _ T.swap.north_unit.swap
  push_cast at hi₀ hi₁ hh₀ hk₀ hh₁ hk₁
  rw [T.base.roll.real_sl l,hi,mul_zero,add_zero]
  exact disk_three a (f j) d' (f h) (f k) _ _ _ _ hj hj' hh hk hs
    (by linarith only [hi₀]) (by linarith only [hi₁]) (by linarith only [hh₀])
    (by linarith only [hk₀]) (by linarith only [hh₁]) (by linarith only [hk₁])

end Triangle

end Oda.Concrete.Smooth

