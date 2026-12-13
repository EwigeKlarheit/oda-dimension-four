import K181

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
theorem y_second (hr:1≤r) (ha:1≤a) (hc:r≤c) (ht:S.climb h (fun f=>f=k)) :
    S.Pos i j h k 2 1 2 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 2 1 2 0
  obtain ⟨y,hy,hy₁,hy₂⟩:=ht
  have hu:0<S.sl l x := by rw [B.side,hi,hh,hk,mul_zero];omega
  have hg:0<S.sl g x := by rw [B.high,hi,hj,hh,hk,show (1:ℤ)-2= -1 by decide,mul_neg_one,mul_zero];omega
  refine ⟨x,B.base.roll.high_strict hh hk ?_ hy hy₁ (hy₂ _ rfl),hi,hj,hh,hk⟩
  intro f hf;rcases B.brim hf with rfl|rfl|rfl|rfl <;> omega

theorem y_first {f:I} (W:S.Lid h k f n) (ht:1≤t) (hs:1≤s) (hp:1≤m)
    (hm:m≤1+n) (hu:t≤1+a*m+b) (hg:s≤1+r*(1-t)+c*m+d') :
    S.Pos i j h k t s m 1 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site t s m 1
  have hl:0≤S.sl l x := by rw [B.side,hi,hh,hk,mul_one];omega
  have hT:0≤S.sl g x := by rw [B.high,hi,hj,hh,hk,mul_one];omega
  have hf:0≤S.sl f x := by rw [W.plane,hk,hh,mul_one];omega
  refine ⟨x,W.low hk (by omega) hf ?_,hi,hj,hh,hk⟩
  intro f hf;rcases B.brim hf with rfl|rfl|rfl|rfl <;> omega

theorem y_unique {f:I} (hz:S.Near z i j) (A:S.Tight z j i h m x)
    (hh:1≤S.sl h x) (hk:S.sl k x=0) (W:S.Lid h k f n) :
    a+b<1 ∨ c+d'<r := by
  by_contra! H
  have he:=W.positive hz.high
  have P:=B.y_first (t:=2) (s:=1) (m:=1) W (by decide) le_rfl le_rfl (by omega)
    (by omega) (by rw [show (1:ℤ)-2= -1 by decide,mul_neg_one];omega)
  have := (A.fixed P.switch hh).2
  omega
end Bend

end Oda.Concrete.Smooth

