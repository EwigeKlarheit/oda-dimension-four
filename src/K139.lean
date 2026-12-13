import K138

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
variable (B:S.Bend v w i j h k g l r a 0 c d')
include B
theorem interior_step (hz:S.Near z i j) (A:S.Tight z i j h m x) (hh:S.sl h x=0)
    (hk:S.sl k x=1) (hd:1≤d') (ht:0≤t) (ht':t≤2) (hc:1≤c+d'*t) :
    S.Pos i j h k 1 2 1 t := by
  obtain ⟨u,N,_⟩ := B.bottom
  have H (d:L4) (hl:S.sl l d=0) (hp:S.sl h d=0) :
      S.sl g d=1+d'*S.sl k d-S.sl j d := by
    rw [B.side,hp,mul_zero,zero_mul] at hl
    rw [B.high,show S.sl i d=1 by omega,hp];ring
  obtain ⟨f,r₁,r₂,R,U⟩ := N.swap.diagonal.capped_sides B.top.swap.diagonal
    (B.enough A hh hk hd) 1 d' (by omega) H
  have E (d:L4) : S.sl f d=1-S.sl k d+r₁*(1-S.sl i d)+(r₂+r₁*a)*S.sl h d := by
    rw [R,B.side];ring
  have hp : 0≤r₁ := by
    obtain ⟨d,hp,hd,hj,hi,hh⟩ := B.base.swap.diagonal.unit
    have := (S.sl_iff _).mp hp f
    rw [E,hd,hi,hh,sub_zero,mul_one,mul_zero] at this
    omega
  have hf : 1≤r₂+r₁*a := by
    have he := E (z-0)
    simp only [sl_sub] at he
    rw [hz.wi] at he
    have ht : 0<(r₂+r₁*a)*S.D z h := by
      linarith only [he,E 0,hz.high f,hz.high k,hp]
    exact pos_of_mul_pos_left ht (by have := hz.high h;omega)
  obtain ⟨y,hi,hj,hh,hk⟩ := B.base.site 1 2 1 t
  have hl : 0≤S.sl l y := by
    have := B.inner_lid.positive hz.high
    rw [B.side,hi,hh,mul_one,zero_mul];omega
  refine ⟨y,B.inner_lid.low hh hl (by omega) ?_,hi,hj,hh,hk⟩
  intro e he
  rcases U e he with rfl|rfl|rfl|rfl
  · omega
  · omega
  · rw [B.high,hi,hj,hh,hk,sub_self,mul_zero,mul_one];omega
  rw [E,hi,hk,hh,sub_self,mul_zero,mul_one];omega
end Bend

end Oda.Concrete.Smooth

