import K193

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
theorem old_positive_y (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z j i h m x)
    (hh:1≤S.sl h x) : S.Stroll j i h k x := by
  rcases B.rate.eq_or_lt with hr|hr
  · exact (B.reverse hr.symm).old_positive_x hz.switch F.swap A hh
  have h₀:=B.positive hz
  have no (q) (P:S.Pos i j h k 2 1 0 q) : False := by have := A.lower P.switch;omega
  by_cases ha:1≤a
  · by_cases hc:r≤c
    · exact B.positive_y_unit hz F A hh hr ha hc
    obtain ⟨ea,ec⟩:=B.deficient hr ha (by omega)
    subst a;subst c
    rcases lt_trichotomy b 0 with hb|hb|hb
    · have eb:b= -1 := by have := B.swap.coeff;omega
      subst b
      exact False.elim (B.no_triple F (by omega))
    · subst b
      exact B.positive_y_mixed hz F A hh hr
    by_cases hd:r≤d'
    · exact False.elim (no _ (B.swap.good_y hr hb hd).swap)
    obtain ⟨eb,ed⟩:=B.swap.deficient hr hb (by omega)
    exact False.elim (no _ (B.swap.bad_y (by omega) eb ed).swap)
  have hb:1≤b := by omega
  by_cases hd:r≤d'
  · exact False.elim (no _ (B.swap.good_y hr hb hd).swap)
  obtain ⟨eb,ed⟩:=B.swap.deficient hr hb (by omega)
  have er:r=1 := by
    by_contra! h'
    exact no _ (B.swap.bad_y (by omega) eb ed).swap
  have ed':d'=0 := by omega
  subst b;subst r;subst d'
  have hc:1≤c := by omega
  rcases (show a= -1 ∨ a=0 by have := B.coeff;omega) with rfl|rfl
  · exact False.elim (B.swap.no_triple F (by decide))
  have h₁:=(A.fixed (B.swap.mixed_y rfl rfl rfl hc).swap.switch hh).2
  have h₂:=(A.fixed (B.swap.opposed hc).swap.switch hh).2
  omega
end Bend

end Oda.Concrete.Smooth

