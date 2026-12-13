import K7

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
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 d')
include T

theorem stopper_wall (he : ¬ S.climb h (fun r => r=g ∨ r=k)) :
    ∃ (l : I) (w : V) (a b : ℤ), S.Board w i l g k ∧ S.level h w=1 ∧
     ∀ x, S.sl l x=1-S.sl h x+b*S.sl k x+a*S.sl g x := by
  obtain ⟨w,m,l,hm,N,ht,hl,_,_⟩ := T.north.rotate.swap.next_j
  have hm' : m=1 := by
    by_contra! hn
    apply he
    refine ⟨w,one_site.mpr (vertex w),show 2 ≤ S.level h w by omega,?_⟩
    rintro r (rfl|rfl)
    · exact N.h0
    exact N.k0
  subst hm'
  let B := S.speed w (S.row h)
  have hr (x) : S.sl h x=1+B i*S.sl i x+B l*S.sl l x+B g*S.sl g x+B k*S.sl k x := by
    rw [N.row_sl,ht]
  have hs : B l= -1 := by
    have hb := hr y₂.val
    rw [show S.sl h y₂.val=0 from T.north.h0,show S.sl i y₂.val=0 from T.north.i0,
      show S.sl l y₂.val=1 from hl,show S.sl g y₂.val=0 from T.north.j0,
      show S.sl k y₂.val=0 from T.north.k0] at hb
    simp only [mul_one,mul_zero] at hb;omega
  have ha : B i=0 := by
    obtain ⟨x,hx,hx₁,hx₂,hx₃,hx₄⟩ := N.unit
    have hf := hr x
    rw [hx₁,hx₂,hx₃,hx₄,mul_one,mul_zero,mul_zero,mul_zero] at hf
    have hu : S.sl h x<2 := by
      by_contra! hn;apply he;refine ⟨x,hx,hn,?_⟩;rintro r (rfl|rfl) <;> assumption
    obtain ⟨y,hy,hy₁,hy₂,hy₃,hy₄⟩ := T.switch.north_unit.switch
    have hw := T.plane y
    rw [hy₁,hy₂,hy₃,hy₄,mul_zero] at hw
    have hf' := hr y
    rw [hy₁,hy₃,hy₄,show S.sl g y=0 by omega,mul_zero,mul_zero,hs] at hf'
    have := (S.sl_iff _).mp hy l
    omega
  refine ⟨l,w,B g,B k,N,ht,fun x => ?_⟩
  rw [hr,hs,ha];ring

end Triangle

end Oda.Concrete.Smooth

