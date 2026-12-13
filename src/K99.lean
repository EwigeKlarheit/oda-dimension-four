import K98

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

theorem force_x {p q:ℤ} (hz:S.Near z i j) (hp:0<p) (hq:0<q)
    (A:S.Ask z j i h k p q m) : 0≤a ∧ 1≤c := by
  have ha := B.need_x hz hp hq A
  have hb := B.swap.need_x hz hq hp A.swap
  refine ⟨ha,?_⟩
  by_contra! hc
  have hd : 1≤d' := by have := B.positive hz;omega
  apply A.forbid B.base.switch hp hq (B.swap.unit_x hb hd).swap.switch
  intro x y P
  have := mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) P.nn.2.2.1
  have := (B.xl P.switch).2
  exact ⟨P.nn.2.2.1,pos_of_mul_pos_right (show 0<d'*y by omega) (by omega)⟩

theorem need_y {p q:ℤ} (hz:S.Near z i j) (hr:1≤r) (hp:0<p) (hq:0<q)
    (A:S.Ask z i j h k p q m) : 0≤a := by
  by_contra! ha
  have ha' : a= -1 := by have := B.coeff;omega
  have hb : 1≤b := by have := B.positive hz;omega
  by_cases hd:r≤d'
  · apply A.forbid B.base hp hq (B.swap.good_y hr hb hd).swap
    intro x y P
    have := mul_nonpos_of_nonpos_of_nonneg ha.le P.nn.2.2.1
    have := (B.yl P).1
    exact ⟨P.nn.2.2.1,pos_of_mul_pos_right (show 0<b*y by omega) (by omega)⟩
  obtain ⟨hb',hd'⟩ := B.swap.deficient hr hb (by omega)
  have bounds (x y:ℤ) (P:S.Pos i j h k 2 1 x y) : 2≤y ∧ (r=1→1≤x) := by
    have hl := B.yl P
    rw [ha',hb',hd'] at hl
    have := P.nn.2.2.1
    have hx : r=1 → 1≤x := by
      intro e
      rw [e,sub_self,zero_mul] at hl
      by_contra! h;rw [show x=0 by omega,mul_zero] at hl;omega
    refine ⟨?_,hx⟩
    by_contra! h
    rw [show x=0 by omega,show y=1 by omega,mul_zero,mul_one] at hl;omega
  by_cases hu : 2≤r
  · exact A.forbid B.base hp hq (B.swap.bad_y hu hb' hd').swap
      (fun x y P=>⟨P.nn.2.2.1,(bounds x y P).1⟩)
  have hc : 1≤c := by have := B.positive hz;omega
  exact A.forbid B.base hp hq (B.swap.minus_y (by omega) hb' hd' ha' hc).swap
    (fun x y P=>⟨(bounds x y P).2 (by omega),(bounds x y P).1⟩)

end Bend

end Oda.Concrete.Smooth

