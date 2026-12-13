import K95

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

theorem spread (Q:S.Pos i j h k 2 1 2 0) (hh:a<b) :
    b=2*a ∧ m=b ∧ S.Pos i j h k 2 1 0 1 := by
  obtain ⟨p,q,r,u,L,R,hpr,huq,h₁,h₂⟩ := A.rim M ha hb
  have hp := L.nn.2.2.1;have hu := R.nn.2.2.2
  have hm := A.low Q;rw [mul_zero,add_zero] at hm
  have hb' := le_mul_of_one_le_right hb.le (show 1≤q by omega)
  have hp' := mul_nonneg ha.le hp
  have he : p=0 := by
    by_contra! he
    have := le_mul_of_one_le_right ha.le (show 1≤p by omega)
    omega
  have he' : q=1 := by
    by_contra! he
    have := mul_le_mul_of_nonneg_left (show 2≤q by omega) hb.le
    omega
  subst p;subst q
  have hr : r=2 := by
    rw [show u=0 by omega,mul_zero,add_zero] at h₂
    rw [mul_zero,zero_add,mul_one] at h₁
    by_contra! h'
    rcases (show r=1 ∨ 3≤r by omega) with rfl|hr
    · omega
    have := mul_le_mul_of_nonneg_left hr ha.le
    omega
  rw [hr,show u=0 by omega,mul_zero] at h₂
  rw [mul_zero,mul_one] at h₁
  exact ⟨by omega,by omega,L⟩

omit M hb in
theorem equal_sum (hz:S.Near z i j) (he:a=b)
    (Q:S.Pos i j h k 2 1 t s) (hs:t+s≤2)
    (P:S.Pos i j h k 1 2 1 0) (R:S.Pos i j h k 1 2 0 1) :
    S.Offer z i j h k a b m := by
  subst b
  have hv := A.low Q
  rw [←mul_add] at hv
  have hx : t+s+1≤S.D z h+S.D z k := by have := hz.high h;have := hz.high k;omega
  have hu := mul_le_mul_of_nonneg_left hx ha.le
  rw [mul_add a (t+s),mul_one,mul_add a (S.D z h)] at hu
  exact Offer.make P R (.inl (by omega)) (by omega) (by omega)

end Ask

end Oda.Concrete.Smooth

