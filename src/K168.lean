import K167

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
variable (T:S.Triangle v y₁ y₂ i j g h k 1 1 0)
include T
theorem far_test (F:S.Final i j) (A:S.Tight z i j h m x) (hh:2≤S.sl h x) : False := by
  obtain ⟨l,hL,hl⟩:=T.swap.expanded F
  by_cases hr:S.climb h (fun r=>r=g)
  · have both (q:ℤ) (hq:1≤q) (hq':q≤2) : S.Pos i j h k 1 2 2 q := by
      obtain ⟨y,hi,hj,hh,hk⟩:=T.base.site 1 2 2 q
      have hg:S.sl g y=0 := by rw [T.plane,hi,hj,hh];ring
      have := hl y (by omega) (by omega) hg.ge (by omega)
      obtain ⟨u,hu,h₁,h₂⟩:=hr
      refine ⟨y,T.north.diagonal.high_strict hh hg ?_ hu h₁ (h₂ _ rfl),hi,hj,hh,hk⟩
      intro e he;rcases hL e he with rfl|rfl|rfl|rfl <;> omega
    exact A.excl (both 1 le_rfl (by decide)) (both 2 (by decide) le_rfl)
      (by have :=A.room;omega) (by decide)
  obtain ⟨y,hi,hj,hh',hk⟩:=T.base.site 1 1 1 1
  have hg:S.sl g y=0 := by rw [T.plane,hi,hj,hh'];ring
  have hl':=hl y (by omega) (by omega) hg.ge (by omega)
  have hy:Site V 1 y := by
    apply base_low ⟨y₂,T.north.h0,T.north.j0⟩ hh' hg
    intro e he;rcases hL e he with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨u,f,e,_,W⟩:=T.north.diagonal.cap hr hy hh' hg (by omega) hy hh' hg (by omega)
  have hT : S.sl g x=S.sl h x-2 := by rw [T.plane,A.real.2.1,A.real.2.2];ring
  have hW:=(S.sl_iff _).mp A.real.1 f
  rw [W.plane,hT] at hW
  have h₃ : 3≤S.sl h x := by
    by_contra! h'
    rw [show S.sl h x-2=0 by omega,mul_zero] at hW;omega
  have he:2≤e := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (show e≤1 by omega) (show 0≤S.sl h x-2 by omega)
    omega
  have both (q:ℤ) (hq:1≤q) (hq':q≤2) : S.Pos i j h k 1 2 3 q := by
    obtain ⟨d,hi,hj,hh,hk⟩:=T.base.site 1 2 3 q
    have hg:S.sl g d=1 := by rw [T.plane,hi,hj,hh];ring
    have hf:0≤S.sl f d := by rw [W.plane,hg,hh,mul_one];omega
    have := hl d (by omega) (by omega) (by omega) (by omega)
    refine ⟨d,W.low hg (by omega) hf ?_,hi,hj,hh,hk⟩
    intro r hr;rcases hL r hr with rfl|rfl|rfl|rfl <;> omega
  exact A.excl (both 1 le_rfl (by decide)) (both 2 (by decide) le_rfl)
    (by have :=A.room;omega) (by decide)
end Triangle

end Oda.Concrete.Smooth

