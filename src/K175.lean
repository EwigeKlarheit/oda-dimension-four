import K174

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
theorem neg_right (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z i j h m x)
    (hh:1≤S.sl h x) (hb:b<0) (hc:c≤0) : False := by
  obtain ⟨eb,ha,hl,_⟩:=B.swap.negative hz hb
  have hl':-1≤c:=hl
  subst b
  have hd:1≤d' := by have := B.positive hz;omega
  by_cases ea:a=1
  · subst a
    exact B.no_triple F (hc.trans B.rate)
  have hr:r=0 := by
    have := B.rate;have := B.coeff
    have := mul_le_mul_of_nonneg_left (show 2≤a by omega) B.rate
    omega
  have hpa:0≤a:=by omega
  have hpd:0≤d':=by omega
  have hy:1≤d'*a+c := by
    have := le_mul_of_one_le_left hpa hd;omega
  have hq:1≤d'*(a-1)+c → False := by
    intro h
    have := (A.fixed (B.swap.strip_x (m:=a-1) rfl (by omega) (by omega) h).swap hh).2
    have := (A.fixed (B.swap.strip_x rfl hpa le_rfl hy).swap hh).2
    omega
  have hs : d'*(a-1)+c<1 := lt_of_not_ge hq
  have ed:d'=1 := by have := le_mul_of_one_le_right hpd (show 1≤a-1 by omega);omega
  subst d'
  simp only [one_mul] at hs
  have ec:c= -1 := by omega
  subst c
  exact (B.reverse hr).swap.no_triple F.swap (by decide)
end Bend

end Oda.Concrete.Smooth

