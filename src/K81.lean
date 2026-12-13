import K80

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

/-- First paired height: a sample away from any one vertex can be replaced in that
vertex chart by one needing at most one unit of either free slack, even with fixed zeros. -/
theorem rebase {R:I→Prop} (hy : Site V 1 y) (hi : S.sl i y=1) (hj : S.sl j y=1)
    (hr : ∀ l, R l → S.sl l y=0) :
    ∃ d,Site V 1 d ∧ S.sl i d=1 ∧ S.sl j d=1 ∧
      ∀ l, l≠i → l≠j → S.level l v=0 → S.sl l d≤1 ∧ (R l→S.sl l d=0) := by
  have H : ∃ a b : ℤ, S.Pos i j h k 1 1 a b ∧ a≤1 ∧ b≤1 ∧
      (R h → a=0) ∧ (R k → b=0) := by
    rcases M.simultaneous (a:=S.sl h y) (b:=S.sl k y) ⟨y,hy,hi,hj,rfl,rfl⟩ with
      H|⟨H,hh⟩|⟨H,hk⟩
    · exact ⟨0,0,H,by omega,by omega,by simp⟩
    · exact ⟨1,0,H,by omega,by omega,fun h'=>by have := hr _ h';omega,by simp⟩
    exact ⟨0,1,H,by omega,by omega,by simp,fun h'=>by have := hr _ h';omega⟩
  obtain ⟨a,b,⟨d,hd,ht,hs,rfl,rfl⟩,hh,hk,hh',hk'⟩ := H
  refine ⟨d,hd,ht,hs,?_⟩
  intro l hl hl' hv
  rcases M.all_rows hv with rfl|rfl|rfl|rfl
  · contradiction
  · contradiction
  · exact ⟨hh,hh'⟩
  exact ⟨hk,hk'⟩

end Board

end Oda.Concrete.Smooth

