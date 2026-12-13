import K109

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

theorem third {W u:I} {m:ℤ} (H:S.Lid h k W 1) (R:S.Lid k l u m)
    (ha:a=1) (hb:b=0) : S.Pos i j h k 2 1 3 2 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 3 2
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  rw [ha,hb] at hl
  have hw := H.plane x;rw [hh,hk] at hw
  have hm := P.major;have hc := P.steep;have hd := P.rear
  refine ⟨x,H.high (R:=fun r=>r=W) hk (by omega) (by omega) (by omega) (fun _=>rfl) ?_ ?_,
    hi,hj,hh,hk⟩
  · intro r hr;rcases P.rim hr with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨y,N,_⟩ := H.bump P.edge.roll
  obtain ⟨d,hd,hk,_,hw,_⟩ := R.jump N.switch.rotate.swap
  have := R.positive P.near.high
  exact ⟨d,hd,by omega,fun _ e=>e.symm ▸ hw⟩

theorem fourth {W u:I} {m:ℤ} (H:S.Lid h k W 1) (R:S.Lid k l u m)
    (ha:a=1) (hb:b=0) : S.Pos i j h k 2 1 2 3 := by
  have hm : 2≤m := by
    have hu := (P.zero hb).2;rw [ha] at hu
    have := H.cost P.near.high
    have hm' := R.cost P.near.high
    have := R.positive P.near.high
    by_contra! hn;rw [show m=1 by omega] at hm';omega
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 2 3
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  rw [ha,hb] at hl
  have h₁ := R.plane x;rw [hk,show S.sl l x=1 by omega,mul_one] at h₁
  have h₂ := H.plane x;rw [hh,hk] at h₂
  have := P.major;have := P.steep;have := P.rear
  refine ⟨x,R.low (by omega) (by omega) (by omega) ?_,hi,hj,hh,hk⟩
  intro e he
  obtain ⟨hne,_,u',hu,_,hu'⟩ := he
  rcases H.sides (h:=e) ⟨⟨u',hu,hu'⟩,hne⟩ with rfl|rfl|hu
  · omega
  · omega
  exact P.sides hu (by omega) (by omega) (by omega) (by omega)

end Pier

end Oda.Concrete.Smooth

