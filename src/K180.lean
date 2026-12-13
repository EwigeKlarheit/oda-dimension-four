import K179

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
variable (B:S.Bend v w i j h k g l r a b 1 (-1))
include B
theorem x_three (hz:S.Near z i j) (W:S.Curtain i j h k g l n)
    (hn:2≤n) (ha:0≤a) (hb:0≤b) (hr:r≤1) : S.Pos i j h k 1 2 3 2 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 1 2 3 2
  have hu:0<S.sl l x := by rw [B.side,hi,hh,hk];have := B.positive hz;omega
  have hg:S.sl g x=0 := by rw [B.high,hi,hj,hh,hk];ring
  refine ⟨x,?_,hi,hj,hh,hk⟩
  by_contra H
  have sides:∀ f,S.adjacent k f → 0≤S.sl f x ∧ (S.sl f x=0 → f=g) := by
    intro f hf
    rcases W f hf with rfl|rfl|rfl|rfl|rfl|T <;> try omega
    · exact ⟨hg.ge,fun _=>rfl⟩
    have := T x hi;rw [hh,hk] at this;omega
  obtain ⟨u,N,_⟩:=B.north
  obtain ⟨y,hy,yi,yj,yh,yk⟩:=B.lift_curtain (s:=3) (t:=3) W (by decide) (by decide)
    (by omega) (by omega) (by decide)
  have yg:S.sl g y=0 := by rw [B.high,yi,yj,yh,yk];ring
  obtain ⟨_,_,e,_,R,he⟩:=N.swap.diagonal.stop_high hz.high hk sides H
    hy yk yg (by omega) hy yk yg (by omega)
  obtain ⟨d,hd,dk,dg,di,dh⟩:=R.jump N.swap.diagonal
  have := (S.sl_iff d).mp hd j
  rw [B.high,di,dh,dk,sub_zero,mul_one] at dg
  omega

theorem x_conflict (hz:S.Near z i j) (A:S.Tight z i j h m x)
    (ha:0≤a) (hb:0≤b) (hr:r≤1) (W:S.Curtain i j h k g l n)
    (hn:S.D z h+1≤n*S.D z k) : False := by
  have hd:=(B.depth hz).2
  have hn':2≤n := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (show n≤1 by omega) (show 0≤S.D z k by have := hz.high k;omega)
    have := B.rate
    omega
  obtain ⟨u,_,Y,hm,_⟩:=B.gentle_y hz
  exact A.excl (B.lift_curtain (t:=3) (s:=2) W (by decide) (by decide)
      (by omega) (by omega) (by decide)) (B.x_three hz W hn' ha hb hr)
      (by have := A.low_y Y;have := B.rate;have := hz.high k;omega) (by decide)
end Bend

end Oda.Concrete.Smooth

