import K97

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
variable (B : S.Bend v w i j h k g l r a b c d')
include B

omit [Fintype I] in
theorem xl (P:S.Pos i j h k 1 2 t s) : 0≤a*t+b*s ∧ 1≤c*t+d'*s := by
  have := B.lower P;rw [sub_self,mul_zero] at this;omega

omit [Fintype I] in
theorem yl (P:S.Pos i j h k 2 1 t s) : 1≤a*t+b*s ∧ r≤c*t+d'*s := by
  have := B.lower P;rw [show (2:ℤ)-1=1 by omega,mul_one] at this;omega

theorem need_x {p q:ℤ} (hz:S.Near z i j) (hp:0<p) (hq:0<q)
    (A:S.Ask z j i h k p q m) : 0≤a := by
  by_contra! ha
  have hh (x y:ℤ) (P:S.Pos j i h k 2 1 x y) : 1≤y := by
    have hy := P.nn.2.2.2
    by_contra! h'
    have he := B.xl P.switch
    rw [show y=0 by omega,mul_zero,mul_zero,add_zero,add_zero] at he
    have := P.nn.2.2.1
    have hx : x=0 := by
      by_contra! h
      have := mul_neg_of_neg_of_pos ha (show 0<x by omega);omega
    rw [hx,mul_zero,mul_zero] at he;omega
  rcases B.negative_x hz ha with ⟨_,U⟩|⟨hd,hc,_,U⟩|⟨_,hc,hd,_,U⟩
  · exact A.forbid B.base.switch hp hq U.switch (fun x y P=>⟨P.nn.2.2.1,hh _ _ P⟩)
  · apply A.forbid B.base.switch hp hq U.switch
    intro x y P
    have he := (B.xl P.switch).2
    have := mul_nonpos_of_nonpos_of_nonneg hd P.nn.2.2.2
    exact ⟨pos_of_mul_pos_right (show 0<c*x by omega) (by omega),hh _ _ P⟩
  apply A.forbid B.base.switch hp hq U.switch
  intro x y P
  have he := (B.xl P.switch).2;rw [hc,hd] at he
  have := hh _ _ P;omega

end Bend

end Oda.Concrete.Smooth

