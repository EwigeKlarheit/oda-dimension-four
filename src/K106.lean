import K105

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Pier
variable (P:S.Pier z v w i j h k g l r n a b c d')
include P

theorem first : S.Pos i j h k 2 1 1 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 1 0
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  have := P.range;have := P.pos;have := P.major
  exact ⟨x,base_low ⟨v,P.base.h0,P.base.k0⟩ hh hk
    (fun _ hu=>P.sides hu (by omega) (by omega) (by omega) (by omega)),hi,hj,hh,hk⟩

theorem side_one : ∃ x,Site V 1 x ∧ S.sl i x=1 ∧ S.sl j x=1 ∧ S.sl h x=0 ∧
    S.sl k x=1 ∧ S.sl l x=0 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 1 1 0 1
  have hl : S.sl l x=0 := by rw [P.side,hi,hj,hh,hk];ring
  have hg : 0≤S.sl g x := by rw [P.high,hi,hj,hh,hk,sub_self,mul_zero,mul_zero];have := P.rear;omega
  exact ⟨x,base_low ⟨v,P.base.k0,P.base.h0⟩ hk hh
    (fun _ hu=>P.sides hu.swap (by omega) (by omega) hg hl.ge),hi,hj,hh,hk,hl⟩

theorem second (hr:S.climb h (fun u=>u=k)) : S.Pos i j h k 2 1 2 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 2 0
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  have := P.range;have := P.pos;have := P.major;have := P.steep
  obtain ⟨y,hy,hyh,hyk⟩ := hr
  refine ⟨x,P.base.roll.high_strict hh hk ?_ hy hyh (hyk k rfl),hi,hj,hh,hk⟩
  intro u hu
  rcases P.rim hu with rfl|rfl|rfl|rfl <;> omega

theorem stop (hr:¬S.climb h (fun u=>u=k)) : ∃ W e,S.Lid h k W e := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := P.first
  obtain ⟨u,W,e,_,L⟩ := P.base.roll.cap hr hx hh hk (by omega) hx hh hk (by omega)
  exact ⟨W,e,L⟩

end Pier

end Oda.Concrete.Smooth

