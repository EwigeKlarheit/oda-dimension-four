import K177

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
variable (B:S.Bend v w i j h k g l r 0 b c d')
include B
theorem x_weak (hc:1≤c) (hr:S.climb h (fun e=>e=l ∨ e=k)) :
    S.Pos i j h k 1 2 2 0 := by
  obtain ⟨y,hy,hy₁,hy₂⟩:=hr
  obtain ⟨u,hi,hj,hu,hu'⟩:=B.base.site 1 2 2 0
  have hg : 0<S.sl g u := by rw [B.high,hi,hj,hu,hu',sub_self,mul_zero,mul_zero];omega
  have hl : S.sl l u=0 := by rw [B.side,hi,hu'];ring
  refine ⟨u,base_high (R:=fun e=>e=l) ⟨v,B.base.h0,B.base.k0⟩ hu hu' ?_
    ⟨y,hy,hy₁,?_⟩,hi,hj,hu,hu'⟩
  · intro e he
    rcases B.brim he with rfl|rfl|rfl|rfl
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    exact ⟨hl.ge,fun _=>rfl⟩
  intro e he
  exact hy₂ _ (Or.symm he)

theorem weak_curtain (hz:S.Near z i j) (hc:1≤c)
    (hr:¬S.climb h (fun e=>e=l ∨ e=k)) :
    ∃ n, S.Curtain i j h k g l n ∧ S.D z h+1≤n*S.D z k := by
  obtain ⟨u,N,_⟩:=B.bottom
  have H (d:L4) (hl:S.sl l d=0) (hk:S.sl k d=0) :
      S.sl g d=1+c*S.sl h d-S.sl j d := by
    rw [B.side,hk,zero_mul,mul_zero] at hl
    rw [B.high,show S.sl i d=1 by omega,hk];ring
  obtain ⟨f,r₁,r₂,R,U⟩:=N.diagonal.capped_sides B.top.diagonal hr 1 c (by omega) H
  have E (d:L4) : S.sl f d=1-S.sl h d+r₁*(1-S.sl i d)+(r₂+r₁*b)*S.sl k d := by
    rw [R,B.side];ring
  have hp : 0≤r₁ := by
    obtain ⟨d,hp,hd,hj,hi,hk⟩ := B.base.diagonal.unit
    have := (S.sl_iff _).mp hp f
    rw [E,hd,hi,hk,sub_zero,mul_one,mul_zero] at this
    omega
  refine ⟨r₂+r₁*b,?_,?_⟩
  · intro e he
    rcases B.swap.inner_lid.sides he with rfl|rfl|he'
    · tauto
    · tauto
    rcases U e he' with rfl|rfl|rfl|rfl <;> try tauto
    right;right;right;right;right
    intro y hi
    rw [E,hi];ring_nf;exact le_rfl
  have hu := E (z-0)
  simp only [sl_sub] at hu
  rw [hz.wi] at hu
  linarith only [hu,E 0,hz.high f,hp]
end Bend

end Oda.Concrete.Smooth

