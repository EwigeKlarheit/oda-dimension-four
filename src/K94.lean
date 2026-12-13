import K93

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- A chord at some integral sum ≤5.  Like Offer, this asks only for its true
length, not that the chord be on a supporting line. -/
def SumHit (S:Smooth V I) (i j h k:I) : Prop :=
  ∃ p q r s:ℤ,S.Pos i j h k 1 2 p q ∧ S.Pos i j h k 1 2 r s ∧ p≠r ∧
    p+q=r+s ∧ p+q≤5

omit [Fintype I] in
theorem SumHit.swap (X:S.SumHit i j h k) : S.SumHit i j k h := by
  obtain ⟨p,q,r,s,P,Q,he,hl,hb⟩ := X
  exact ⟨q,p,s,r,P.swap,Q.swap,by omega,by omega,by omega⟩

omit [Fintype I] in
theorem SumHit.units (P:S.Pos i j h k 1 2 1 0) (Q:S.Pos i j h k 1 2 0 1) :
    S.SumHit i j h k := ⟨1,0,0,1,P,Q,by omega,by omega,by omega⟩

omit [Fintype I] in
theorem SumHit.pay (X:S.SumHit i j h k) (hz:S.Near z i j) (ha:0<a)
    (hm:m≤a) : S.Offer z i j h k a a m := by
  obtain ⟨p,q,r,s,P,Q,he,hl,hb⟩ := X
  exact Offer.make P Q (.inl he) (by rw [← mul_add,← mul_add,hl]) (by
    rw [← mul_add,← mul_add]
    have hh : p+q+1 ≤ S.D z h+S.D z k := by have := hz.high h;have := hz.high k;omega
    have hu := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_add a (p+q),mul_one] at hu;omega)

def NewRay (S:Smooth V I) (z:L4) (i j h k:I) := ∀ a b m:ℤ,0<a → 0<b →
  S.Ask z i j h k a b m → S.Offer z i j h k a b m

theorem NewRay.swap (N:S.NewRay z i j h k) : S.NewRay z i j k h :=
  fun a b m ha hb A => (N b a m hb ha A.swap).swap

end Oda.Concrete.Smooth

