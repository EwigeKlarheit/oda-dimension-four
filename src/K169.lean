import K168

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k 1 c 1)
include T
theorem far_pair (hz:S.Near z i j) (hc:c≤1) (A:S.Tight z i j h m x) (hh:1≤S.sl h x) :
    False := by
  have hn : ¬S.climb k (fun r=>r=g ∨ r=h) := by
    intro he
    have := A.lower (T.swap.axis_two he (t:=1) (s:=2) le_rfl (by decide) (by decide)).swap
    omega
  obtain ⟨l,a,b,U⟩:=T.swap.stop hn
  have ha : a≤1 := by
    by_contra! he
    have := A.lower (T.swap.three U he (t:=1) (s:=2) (by decide) (by decide) (by decide)).swap
    omega
  have hb : 1-c≤b := by
    by_contra! he
    have h₁:=U.depth z
    have h₂:=T.depth z
    rw [hz.wi,hz.wj] at h₂
    linarith [hz.high l,
      mul_le_mul_of_nonneg_right ha (show 0≤S.D z g by have := hz.high g;omega),
      mul_nonpos_of_nonpos_of_nonneg (show b+c≤0 by omega)
        (show 0≤S.D z h by have := hz.high h;omega)]
  have P:= (T.swap.offaxis U (m:=2-c) (t:=1) (s:=2) (by omega) (by omega)
    (by decide) (by decide) (by omega)).swap
  obtain ⟨hx,hy⟩:=A.fixed P hh
  have H:¬S.Pos i j h k 1 1 0 0:=by
    intro Q;have:=T.bound Q
    rw [mul_zero] at this;omega
  obtain ⟨_,y,hs,ht,hu,hw',hw⟩ := show m=S.sl h x ∧ S.Pos i j h k 2 1 (S.sl h x) (S.sl k x+1)
    from A.matched T.base (T.base.unit_triangle hz H).1
  obtain ⟨u,N,_⟩:=U.north
  obtain ⟨w,E,_⟩:=U.east
  have M:S.Board y₂ k i g h := T.north.switch.swap.diagonal
  have B:S.Board y₁ k j g h := T.east.swap.diagonal
  have Q:S.Quad y₂ u y₁ w k i g h j l 1 1 1 :=
    ⟨M,N.switch,B,E.switch,zero_lt_one,fun x hg hh=>by rw [U.wall,hh,hg];ring,
      fun x hg hh=>by rw [T.plane,hh,mul_zero] at hg;omega⟩
  obtain ⟨d,hi,hj,hh,hk⟩:=T.base.site 1 2 1 (3-c)
  have hg:S.sl g d=1 := by rw [T.plane,hi,hj,hh,hk];ring
  have yg:S.sl g y=1 := by rw [T.plane,ht,hu,hw',hw,hx,hy];ring
  have yl:=(S.sl_iff _).mp hs l
  have hl:S.sl l d=S.sl l y := by rw [U.wall,U.wall,hg,yg,hk,hw,hh,hw',hx,hy];ring
  have hd:Site V 1 d := by
    refine base_pair (R:=fun r=>r=l ∧ S.sl l d=0) ⟨y₂,M.h0,M.k0⟩ M.hk hg hh ?_ hs yg (hw'.trans hx) ?_
    · intro r hr
      rcases Q.brim hr with e|e|e|e <;> subst r <;> try omega
      by_cases e:S.sl l d=0
      · exact ⟨e.ge,fun _=>⟨rfl,e⟩⟩
      omega
    rintro r ⟨rfl,he⟩;omega
  have := (A.fixed ⟨d,hd,hi,hj,hh,hk⟩ hx.ge).2;omega
end Triangle

end Oda.Concrete.Smooth

