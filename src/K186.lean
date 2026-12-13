import K185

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
variable (B:S.Bend v w i j h k g l r a b c d')
include B
theorem positive_y_unit (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z j i h m x)
    (hh:1≤S.sl h x) (hr:1≤r) (ha:1≤a) (hc:r≤c) : S.Stroll j i h k x := by
  obtain ⟨hx,hy⟩:=A.fixed (B.good_y hr ha hc).switch hh
  by_cases ht:S.climb h (fun e=>e=k)
  · exact A.flat_step hy (by rw [hx];exact (B.y_second hr ha hc ht).switch)
  obtain ⟨_,f,n,_,W⟩:=B.base.roll.cap ht A.real.1 hx hy
    (by rw [A.real.2.2];decide) A.real.1 hx hy (by rw [A.real.2.1];decide)
  have he:=B.y_unique hz A hh hy W
  have h₁:=B.cap_bound W
  have h₂:=B.swap.coeff
  have h₃:=mul_le_mul_of_nonneg_left ha B.rate;rw [mul_one] at h₃
  by_cases hb:b<0
  · have eb:b= -1 := by omega
    have := B.minus_bound eb
    have ea:a=1 := by
      by_contra! h'
      have := mul_le_mul_of_nonneg_left (show 2≤a by omega) B.rate
      omega
    subst a;subst b
    exact False.elim (B.neg_y hz F hr A W)
  have hv:=mul_nonneg B.rate (show 0≤b by omega)
  have ed:d'= -1 := by omega
  have eb:b=0 := by
    by_contra! h'
    have := le_mul_of_one_le_right B.rate (show 1≤b by omega)
    omega
  have ea:a=1 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left (show 2≤a by omega) B.rate
    omega
  subst a;subst b;subst d'
  exact False.elim (B.paired_triangle F (by omega))
end Bend

end Oda.Concrete.Smooth

