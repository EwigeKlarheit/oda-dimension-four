import L53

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

theorem strip_affine (a b x y m n f g z:ℝ) (hx:a≤x) (hx':x≤b) (hy:0≤y)
    (hy':y≤m+n*x)
    (ha:0≤z+f*a) (ha':0≤z+f*a+g*(m+n*a)) (hb:0≤z+f*b) (hb':0≤z+f*b+g*(m+n*b)):
    0≤z+f*x+g*y:=by
  have line (r s:ℝ) (h₁:0≤r+s*a) (h₂:0≤r+s*b) : 0≤r+s*x:=by
    rcases le_total 0 s with h|h
    · exact h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hx h) _)
    exact h₂.trans (add_le_add_right (mul_le_mul_of_nonpos_left hx' h) _)
  rcases le_total 0 g with h|h
  · exact add_nonneg (line z f ha hb) (mul_nonneg h hy)
  have H:=line (z+g*m) (f+g*n) (by linarith only [ha']) (by linarith only [hb'])
  linarith only [H,mul_le_mul_of_nonpos_left hy' h]

end Oda.Concrete.Smooth

