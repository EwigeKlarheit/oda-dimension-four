import K96

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Ask
variable (A:S.Ask z i j h k a b m) (M:S.Board v i j h k) (ha:0<a) (hb:0<b)
include A M ha hb

theorem slope (hc:a<b)
    (hl : ∀ p q,S.Pos i j h k 2 1 p q → a*p+b*q=m → p+q≤2) :
    S.Pos i j h k 2 1 2 0 ∧ b=2*a ∧ m=b ∧ S.Pos i j h k 2 1 0 1 := by
  obtain ⟨p,q,r,u,L,R,hpr,huq,h₁,h₂⟩ := A.rim M ha hb
  have hp := L.nn.2.2.1;have hu := R.nn.2.2.2
  have hh : p+2≤r := by
    by_contra! hh
    have he : r=p+1 := by omega
    rw [he,mul_add,mul_one] at h₂
    have := mul_le_mul_of_nonneg_left (show u+1≤q by omega) hb.le
    rw [mul_add,mul_one] at this;omega
  have := hl r u R h₂
  rw [show r=2 by omega,show u=0 by omega] at R
  exact ⟨R,A.spread M ha hb R hc⟩

theorem unequal (hz:S.Near z i j) (hc:a<b)
    (hl : ∀ p q,S.Pos i j h k 2 1 p q → a*p+b*q=m → p+q≤2)
    (P:S.Pos i j h k 1 2 0 1)
    (Q:S.Pos i j h k 2 1 2 0 → S.Pos i j h k 1 2 2 0) :
    S.Offer z i j h k a b m := by
  obtain ⟨H,he,hm,_⟩ := A.slope M ha hb hc hl
  apply Offer.make P (Q H) (.inl (by omega)) (by omega)
  have := mul_le_mul_of_nonneg_left (hz.high h) ha.le
  have := mul_le_mul_of_nonneg_left (hz.high k) hb.le
  omega

omit M in
theorem charge (he:a*t+b*s=m)
    (U:S.Pos i j h k 2 1 n c) (hn:n≤t) (hc:c≤s) : n=t ∧ c=s :=
  force_low ha hb hn hc (he.trans_le (A.low U))

end Ask

end Oda.Concrete.Smooth

