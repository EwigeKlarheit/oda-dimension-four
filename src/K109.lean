import K108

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

theorem positive_one {W:I} {e:ℤ} (H:S.Lid h k W e) (ht:1≤t) (ht':t≤1+e) :
    S.Pos i j h k 2 1 t 1 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 t 1
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  have hw := H.plane x;rw [hh,hk,mul_one] at hw
  have hm := P.major;have hd := P.rear
  have := le_mul_of_one_le_right (show 0≤a by have := P.pos;omega) ht
  have := le_mul_of_one_le_right (show 0≤c by have := P.steep;omega) ht
  have := P.pos;rw [sub_self,mul_zero] at hl
  exact ⟨x,H.low hk (by omega) (by omega) (fun _ hu=>P.sides hu
    (by omega) (by omega) (by omega) (by omega)),hi,hj,hh,hk⟩

theorem rising {W:I} {e:ℤ} (H:S.Lid h k W e) (ht:1≤t) (ht':t<1+2*e)
    (hv:b+1≤a*t) : S.Pos i j h k 2 1 t 2 ∨
      (t=1 ∧ b=0 ∧ a=1 ∧ ∃ (u:I) (m:ℤ), S.Lid k l u m) := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 t 2
  by_cases hx:Site V 1 x
  · exact .inl ⟨x,hx,hi,hj,hh,hk⟩
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  rw [show (2:ℤ)-1=1 by omega,mul_one] at hl
  have hw := H.plane x;rw [hh,hk] at hw
  have hm := P.major;have hd := P.rear
  have := le_mul_of_one_le_right (show 0≤c by have := P.steep;omega) ht
  have hs (u) (hu:S.adjacent k u) : 0≤S.sl u x ∧ (S.sl u x=0→u=l) := by
    rcases H.sides hu with rfl|rfl|ha
    · omega
    · omega
    rcases P.rim ha with rfl|rfl|rfl|rfl <;> constructor <;> first | omega | exact fun _=>rfl
  have hle : a*t=b+1 := by
    by_contra! hn
    apply hx
    apply high_criterion hk (S.reach P.near.high k)
    intro u hu;obtain ⟨h₁,h₂⟩ := hs u hu
    refine ⟨h₁,fun e=>?_⟩
    rw [h₂ e] at e;omega
  have ha := P.pos
  obtain ⟨y,hy,_,hyj,hyh,hyk,hyl⟩ := P.side_one
  have he := H.positive P.near.high
  obtain ⟨d,hdi,hdj,hdh,hdk⟩ := P.base.site (1+a) 1 1 1
  have hdl : S.sl l d=0 := by rw [P.side,hdi,hdj,hdh,hdk];ring
  have hdg : 0≤S.sl g d := by
    rw [P.high,hdi,hdj,hdh,hdk,show 1-(1+a)= -a by omega,mul_neg,mul_one,mul_one]
    have := P.slope;omega
  have hd' := H.low hdk (by omega) (show 0≤S.sl W d by rw [H.plane,hdk,hdh];omega)
    (fun _ hu=>P.sides hu (by omega) (by omega) hdg hdl.ge)
  have hdh' : 0<S.sl h d := by omega
  obtain ⟨_,u,m,R,U,_⟩ := P.edge.roll.switch.rotate.swap.stop_high
    P.near.high hk hs hx hd' hdk hdl hdh' hy hyk hyl (by omega)
  have hb := P.no_lid U
  have := le_mul_of_one_le_right (show 0≤a by omega) ht
  have := le_mul_of_one_le_left (show 0≤t by omega) ha
  exact .inr ⟨by omega,hb,by omega,_,_,U⟩

end Pier

end Oda.Concrete.Smooth

