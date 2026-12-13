import K30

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
variable (B : S.Bend v w i j h k g l r a b c d')
include B

omit [Fintype I] in
theorem fromTop (x : L4) :
    S.sl j x=1-S.sl g x+r*S.sl l x+(c-r*a)*S.sl h x+(d'-r*b)*S.sl k x := by
  linear_combination B.high x - r*B.side x

omit [Fintype I] in
theorem center : S.Pos i j h k 1 1 0 0 :=
  ⟨w,one_site.mpr (vertex w),B.first,B.second,B.top.h0,B.top.k0⟩

theorem minor (hr : 1≤r) : S.Pos i j h k 0 1 1 0 := by
  obtain ⟨u,N,hu⟩ := B.north
  have hp : S.Pos j h i k (1+r) 0 0 0 :=
    ⟨u,one_site.mpr (vertex u),hu,N.h0,N.i0,N.k0⟩
  obtain ⟨x,hx,hj,hh,hi,hk⟩ := B.base.switch.rotate.swap.long_corner (by omega) hp
  exact ⟨x,hx,hi,hj,hh,hk⟩

theorem top_step (hc : 0 ≤ c-r*a) : S.Pos i j h k (1+a) 1 1 0 := by
  obtain ⟨x,hx,hj,hl,hh,hk⟩ := B.top.switch.vertical_on
    (g:=j) (a:=c-r*a) (b:=d'-r*b) (fun x hl=>by rw [B.fromTop,hl];ring) hc
  have ht := B.side x
  rw [hl,hh,hk,mul_zero,mul_one] at ht
  exact ⟨x,hx,by omega,hj,hh,hk⟩

theorem steep (hc : c-r*a= -1) :
    (S.Pos i j h k (1+c) 1 r 0) ∧
    (0≤d'-r*b → S.Pos i j h k (1+a*(d'-r*b)+b) 1 (d'-r*b) 1) := by
  have hw (x) : S.sl h x=1-S.sl j x+r*S.sl l x+(d'-r*b)*S.sl k x-S.sl g x := by
    have := B.fromTop x;rw [hc] at this;linarith
  constructor
  · obtain ⟨x,hx,hj,hg,hl,hk⟩ := B.top.diagonal.vertical_on
      (g:=j) (a:=r) (b:=d'-r*b) (fun x hg=>by rw [hw,hg];ring) B.rate
    have hh := hw x;rw [hj,hl,hk,hg,mul_one,mul_zero] at hh
    have ht := B.side x;rw [hl,hk,show S.sl h x=r by omega,mul_zero] at ht
    exact ⟨x,hx,by linarith,hj,by omega,hk⟩
  intro hd
  obtain ⟨x,hx,hj,hg,hk,hl⟩ := B.top.diagonal.swap.vertical_on
    (g:=j) (a:=d'-r*b) (b:=r) (fun x hg=>by rw [hw,hg];ring) hd
  have hh := hw x;rw [hj,hl,hk,hg,mul_one,mul_zero] at hh
  have ht := B.side x;rw [hl,hk,show S.sl h x=d'-r*b by omega,mul_one] at ht
  exact ⟨x,hx,by omega,hj,by omega,hk⟩

end Bend

end Oda.Concrete.Smooth

