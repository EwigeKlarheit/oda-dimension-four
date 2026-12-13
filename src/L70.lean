import L69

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

namespace Board
variable (M : S.Board v i j h k)
include M

theorem offset_triangle {p:R4} (hi:S.val p i=t) (hj:S.val p j=s)
    (hh:1≤S.val p h) (hk:S.val p k≤1) (hk':S.val p h≤1+S.val p k)
    (R₁:S.Pos i j h k t s 1 0) (R₂:S.Pos i j h k t s 1 1)
    (R₃:S.Pos i j h k t s 2 1) : p∈hull V:=by
  refine (S.val_hull _).mpr ?_
  intro l
  let f (n):ℝ:=S.speed v (S.row l) n
  let z:ℝ:=S.level l v+f i*t+f j*s
  have ok (x y:ℤ) (Q:S.Pos i j h k t s x y):
      0≤z+f h*x+f k*y:=by
    unfold z f;exact_mod_cast (M.support _ _ _ _).mp Q l
  have h₁:=ok _ _ R₁
  have h₂:=ok _ _ R₂
  have h₃:=ok _ _ R₃
  push_cast at h₁ h₂ h₃
  rw [M.real_sl l,hi,hj]
  change 0≤z+f h*S.val p h+f k*S.val p k
  linarith only [mul_nonneg h₁ (sub_nonneg.mpr hk),mul_nonneg h₂ (sub_nonneg.mpr hk'),
    mul_nonneg h₃ (sub_nonneg.mpr hh)]

end Board

end Oda.Concrete.Smooth

