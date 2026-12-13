import K192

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
variable (B:S.Bend v w i j h k g l r 1 0 (r-1) d')
include B
theorem positive_y_mixed (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z j i h m x)
    (hh:1≤S.sl h x) (hr:1≤r) : S.Stroll j i h k x := by
  rcases lt_or_ge d' 1 with hd|hd
  · have hr':2≤r := by have := B.positive hz;omega
    have h₁:=B.swap.coeff;rw [mul_zero] at h₁
    rcases (show d'= -1 ∨ d'=0 by omega) with rfl|rfl
    · exact False.elim (B.paired_triangle F (by omega))
    exact False.elim (B.trapezoid_block F hr' A)
  obtain ⟨hx,hy⟩:=A.fixed (B.mixed_y rfl rfl rfl hd).switch hh
  by_cases he:r=1
  · subst r
    apply A.step (B.opposed hd).switch (by omega)
    intro p q P _
    have hq:1≤q := by
      have := (B.lower P.switch).2
      have := P.nn.2.2.2
      by_contra! H
      have hu:=(B.lower P.switch).2
      rw [show q=0 by omega,mul_zero] at hu;omega
    rw [hy,sub_self,mul_zero];omega
  apply A.step (B.bad_y (by omega) rfl rfl).switch (by omega)
  intro p q P hp
  rw [hx,hy,zero_sub,mul_neg_one]
  by_contra! H
  have := P.nn.2.2.2
  have hu:=(B.lower P.switch).2
  rw [show q=0 by omega,show p=1 by omega,mul_zero,mul_one] at hu
  omega
end Bend

end Oda.Concrete.Smooth

