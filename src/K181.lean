import K180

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
variable (B:S.Bend v w i j h k g l r a b c d')
include B
theorem old_positive_x (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z i j h m x)
    (hh:1≤S.sl h x) : S.Stroll i j h k x := by
  rcases lt_or_ge a 0 with ha|ha
  · exact B.neg_left hz F A hh ha
  have hc:1≤c := by
    by_contra! he
    rcases lt_or_ge b 0 with hb|hb
    · exact B.neg_right hz F A hh hb (by omega)
    have := A.lower (B.swap.unit_x hb (by have := B.positive hz;omega)).swap;omega
  obtain ⟨hx,hy⟩:=A.fixed (B.unit_x ha hc) hh
  by_cases P:S.Pos i j h k 1 2 2 0
  · exact A.flat_step hy (by rw [hx];exact P)
  obtain ⟨hr,n,W,hn⟩:=B.make_curtain hz ha hc P
  obtain ⟨hb,ec,ed,hr'⟩:=B.negative_combined hz F ha hc hr (B.x_unique hz A ha hh hy W hn)
  subst c;subst d'
  exact False.elim (B.x_conflict hz A ha hb hr' W hn)
end Bend

end Oda.Concrete.Smooth

