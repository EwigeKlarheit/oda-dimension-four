import K148

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf

theorem pitch {H n a b c d' e q:ℤ}
    (ha:0≤H-n+a)
    (hb:0<H+n*c+a)
    (hc:0≤H-n+a+b*(1+e))
    (hd:0≤H+n*(c+d'*(1+e))+a+b*(1+e))
    (he:n=0→q=1+e→0<H-n+a+b*(1+e))
    (hq:0<q) (hq':q≤1+e)
    (hT:1≤c+d'*q) (hT':q=1+e→1<c+d'*q) :
    1≤H+n+a+b*q := by
  rcases lt_trichotomy n 0 with hn|hn|hn
  · by_cases h:q=1+e
    · have :=mul_neg_of_neg_of_pos hn (show 0<c+d'*q-1 by have := hT' h;omega)
      subst q;linarith
    have hu : 0<H+n*(c+d'*q)+a+b*q := by
      apply pos_of_mul_pos_right _ (show 0≤1+e by omega)
      linear_combination mul_pos (show 0<1+e-q by omega) hb + mul_nonneg hq.le hd
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le (show 0≤c+d'*q-1 by omega)]
  · by_cases h:q=1+e
    · have := he hn h;subst q;omega
    subst n
    rw [zero_mul] at hb;rw [sub_zero] at hc
    have hu : 0<H+a+b*q := by
      apply pos_of_mul_pos_right _ (show 0≤1+e by omega)
      rw [add_zero] at hb
      linear_combination mul_pos (show 0<1+e-q by omega) hb + mul_nonneg hq.le hc
    omega
  have hu : 0≤H-n+a+b*q := by
    apply nonneg_of_mul_nonneg_right _ (show 0<1+e by omega)
    linear_combination mul_nonneg (show 0≤1+e-q by omega) ha + mul_nonneg hq.le hc
  omega

end Shelf

end Oda.Concrete.Smooth

