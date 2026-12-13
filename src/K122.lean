import K121

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Awning
variable {H:ℤ} (R:S.Awning v w i j h k g H n c d')
include R
theorem costly (hc:3≤H+c) (hn:¬S.Pos i j h k 1 2 1 0) :
    ∃ l b,S.Spring i h l k b := by
  have P := R.base.long_corner (by decide) R.middle
  have Q : S.Pos i g h k 1 1 0 0 := by
    obtain ⟨x,hx,hi,hj,hh,hk⟩ := R.base.unit
    have he := R.high x;rw [hi,hj,hh,hk,mul_one,mul_zero,mul_zero] at he
    exact R.north.long_corner (m:=1) (n:=S.sl g x) (by have := R.tall;omega)
      ⟨x,hx,hi,rfl,hh,hk⟩
  rcases R.base.next_cost P with ⟨u,U,hu⟩|he
  · rcases R.north.next_cost Q with ⟨s,⟨x,hx,hi,hg,hh,hk⟩,hs⟩|he
    · have he := R.high x;rw [hg,hi,hh,hk,mul_one,mul_one,mul_zero] at he
      exact False.elim (hn (R.base.along_j U ⟨x,hx,hi,rfl,hh,hk⟩ (by omega) (by omega)))
    exact he
  exact he

theorem band (W:S.Spring i h l k b) (hu:0≤t) (hv:t≤b) (ht : 2≤H+c*t+d') :
    S.Pos i j h k 1 2 t 1 := by
  obtain ⟨u,M⟩ := R.base.sprung W
  obtain ⟨y,N⟩ := R.north.sprung W
  have V (x:L4) : S.sl l x=1-S.sl i x+(-1)*S.sl h x+b*S.sl k x :=
    by rw [W.plane];ring
  obtain ⟨x,hx,hi,hg,hh,hk⟩ := N.vertical_strip V hu hv
  rw [R.high,hi,hh,hk,mul_one,mul_one] at hg
  exact R.base.along_j (M.vertical_strip V hu hv) ⟨x,hx,hi,rfl,hh,hk⟩ (by omega) (by omega)

theorem transposed (W:S.Spring i h l k b) (hb:1≤b) : S.Pos i j h k 2 1 0 1 := by
  obtain ⟨u,M⟩ := R.base.sprung W
  have F:S.FlatTop v u j i h k l (-1) b := ⟨R.base.switch,M.switch,fun x=>by
    rw [W.plane];ring,R.middle.switch,(R.base.long_corner (by decide) R.middle).switch⟩
  exact (F.swap.one hb).swap.switch
end Awning

end Oda.Concrete.Smooth

