import K176

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- At t=1, describe all neighbours of q=0.  Outside the five named rows, the
remaining width admits 1 - p + e q as a lower bound. -/
def Curtain (S:Smooth V I) (i j h k g l:I) (n:ℤ) :=
   ∀ f, S.adjacent k f →
      f=i ∨ f=j ∨ f=h ∨ f=g ∨ f=l ∨ ∀y:L4, S.sl i y=1 →
        1-S.sl h y+n*S.sl k y≤S.sl f y

namespace Bend
variable (B:S.Bend v w i j h k g l r a b c d')
include B

theorem curtain {f:I} (W:S.Lid h k f n) : S.Curtain i j h k g l n := by
  intro f' hf
  rcases W.sides hf with rfl|rfl|ht
  · tauto
  · right;right;right;right;right
    intro y _
    exact (W.plane _).ge
  have := B.brim ht
  tauto

theorem x_second (ha:1≤a) (hc:1≤c) (hr:S.climb h (fun f=>f=k)) :
    S.Pos i j h k 1 2 2 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 1 2 2 0
  obtain ⟨y,hy,hy₁,hy₂⟩:=hr
  have hu:0<S.sl l x := by rw [B.side,hi,hh,hk,mul_zero];omega
  have hg:0<S.sl g x := by rw [B.high,hi,hj,hh,hk,sub_self,mul_zero,mul_zero];omega
  refine ⟨x,B.base.roll.high_strict hh hk ?_ hy hy₁ (hy₂ _ rfl),hi,hj,hh,hk⟩
  intro f hf;rcases B.brim hf with rfl|rfl|rfl|rfl <;> omega

theorem lift_curtain (W:S.Curtain i j h k g l n) (hs:0≤s) (ht:0≤t)
    (hp:t≤1+n) (hu:0≤a*t+b) (hg:s≤1+c*t+d') : S.Pos i j h k 1 s t 1 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 1 s t 1
  have hl:0≤S.sl l x := by rw [B.side,hi,hh,hk,mul_one];omega
  have hT:0≤S.sl g x := by rw [B.high,hi,hj,hh,hk,sub_self,mul_zero,mul_one];omega
  refine ⟨x,low_criterion hk ?_,hi,hj,hh,hk⟩
  intro f hf
  rcases W f hf with rfl|rfl|rfl|rfl|rfl|H <;> try omega
  have := H x hi;rw [hk,mul_one] at this;omega

end Bend

end Oda.Concrete.Smooth

