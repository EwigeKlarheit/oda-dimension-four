import K107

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

theorem simplex (ha:a=1) (hb:b=0) {W:I} {e:ℤ} (H:S.Spring h k W l e) (he:2≤e) :
    S.SumHit j i h k := by
  have hm := P.major;have hc := P.steep;have hd := P.rear
  have low : S.Pos i j h k 2 1 2 1 := by
    obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 2 1
    obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
    rw [ha,hb] at hl
    have hw := H.plane x
    rw [hh,hk,show S.sl l x=1 by omega,mul_one] at hw
    exact ⟨x,H.low (by omega) (by omega) (by omega) (by omega)
      (fun _ hu=>P.sides hu (by omega) (by omega) (by omega) (by omega)),hi,hj,hh,hk⟩
  have high : S.Pos i j h k 2 1 3 0 := by
    obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 3 0
    obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
    rw [ha,hb] at hl
    have hw := H.plane x
    rw [hh,hk,show S.sl l x=2 by omega] at hw
    refine ⟨x,H.high (R:=fun u=>u=k) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun _=>rfl) (by omega) ?_ ?_,hi,hj,hh,hk⟩
    · intro u hu
      rcases P.rim hu with rfl|rfl|rfl|rfl <;> omega
    obtain ⟨d,hd,hh,hj,hi,hk⟩ := P.base.diagonal.unit
    have hf := P.side d
    rw [hh,hj,hi,hk,ha,hb,(P.zero hb).1] at hf
    exact ⟨d,hd,by omega,fun _ e=>e.symm ▸ hk⟩
  exact ⟨2,1,3,0,low.switch,high.switch,by omega,by omega,by omega⟩

end Pier

end Oda.Concrete.Smooth

