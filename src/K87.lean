import K86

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

theorem quad : ∃ u y,S.Quad v u y w i j h k g l 1 (1+r) (-r) := by
  obtain ⟨u,U,_⟩ := B.bottom
  obtain ⟨y,Y,_⟩ := B.north
  exact ⟨u,y,B.base,U,Y,B.top,zero_lt_one,fun x hh hk=>by rw [B.side,hh,hk];ring,
    fun x hh hk=>by rw [B.high,hh,hk];ring⟩

theorem brim {e:I} (he:S.brim h k e) : e=i ∨ e=j ∨ e=g ∨ e=l := by
  obtain ⟨_,_,Q⟩ := B.quad
  exact Q.brim he

theorem lift_x (ht:0<t) (hs:0<s) (hu:t<1+2*a) (hg:s<1+r*(1-t)+2*c)
    (hy:S.Pos i j h k n m 2 0) : S.Pos i j h k t s 2 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := B.base.site t s 2 0
  obtain ⟨y,hy,_,_,hyh,hyk⟩ := hy
  refine ⟨x,B.base.roll.high_strict hh hk ?_ hy hyh.ge hyk,hi,hj,hh,hk⟩
  intro e he
  rcases B.brim he with rfl|rfl|rfl|rfl
  · exact hi.trans_gt ht
  · exact hj.trans_gt hs
  · rw [B.high,hi,hj,hh,hk,mul_zero];omega
  rw [B.side,hi,hh,hk,mul_zero];omega

theorem lift_xy (hz:S.Near z i j) (ht:0<t) (hs:0<s) (hu:t<1+a+b)
    (hg:s<1+r*(1-t)+c+d') : S.Pos i j h k t s 1 1 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := B.base.site t s 1 1
  refine ⟨x,B.base.roll.pair_strict hz.high hh hk ?_,hi,hj,hh,hk⟩
  intro e he
  rcases B.brim he with rfl|rfl|rfl|rfl
  · exact hi.trans_gt ht
  · exact hj.trans_gt hs
  · rw [B.high,hi,hj,hh,hk,mul_one,mul_one];omega
  rw [B.side,hi,hh,hk,mul_one,mul_one];omega

end Bend

end Oda.Concrete.Smooth

