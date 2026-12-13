import K94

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

theorem forbid (P:S.Pos i j h k 2 1 t s)
    (H:∀ p q,S.Pos i j h k 2 1 p q → t≤p ∧ s≤q) : False := by
  obtain ⟨p,q,r,u,L,R,hpr,_,h₁,h₂⟩ := A.rim M ha hb
  have L' := H _ _ L
  have R' := H _ _ R
  have := force_low ha hb R'.1 R'.2 (h₂.trans_le (A.low P))
  omega

theorem units (P:S.Pos i j h k 2 1 1 0) (Q:S.Pos i j h k 2 1 0 1) :
    a=b ∧ m=a := by
  obtain ⟨p,q,r,u,L,R,hpr,huq,h₁,h₂⟩ := A.rim M ha hb
  have hp := L.nn.2.2.1;have hu := R.nn.2.2.2
  have hx := force_low ha hb (t:=r) (s:=u) (p:=1) (q:=0) (by omega) hu (h₂.trans_le (A.low P))
  have hy := force_low ha hb (t:=p) (s:=q) (p:=0) (q:=1) hp (by omega) (h₁.trans_le (A.low Q))
  rw [← hx.1,← hx.2,mul_one,mul_zero] at h₂
  rw [← hy.1,← hy.2,mul_one,mul_zero] at h₁
  omega

theorem from_units (hz:S.Near z i j) (P:S.Pos i j h k 2 1 1 0)
    (Q:S.Pos i j h k 2 1 0 1) (X:S.SumHit i j h k) :
    S.Offer z i j h k a b m := by
  obtain ⟨rfl,rfl⟩ := A.units M ha hb P Q
  exact X.pay hz ha le_rfl

end Ask

end Oda.Concrete.Smooth

