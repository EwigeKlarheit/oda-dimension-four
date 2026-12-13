import K130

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
variable (T:S.Triangle v y₁ y₂ i j g h k 1 c d')
include T
theorem only_two (hz:S.Near z i j) (A:S.Tight z i j h m x)
    (hh:S.sl h x=0) : d'=1 ∧ S.sl k x=2 ∧ S.climb k (fun r=>r=g ∨ r=h) := by
  have hn : ¬ S.Pos i j h k 1 1 0 0 := by
    intro P;have := T.bound P
    rw [mul_zero,mul_zero] at this;omega
  obtain ⟨_,t,P,ht⟩ := A.sharing T.base (T.base.unit_triangle hz hn).1 hh
  have hs := T.lower (A.on_grid hh k) (by decide)
  rw [mul_zero,zero_add] at hs
  have hd := pos_of_mul_pos_left (show 0<d'*S.sl k x by omega) ((S.sl_iff _).mp A.real.1 k)
  have he : d'=1 := by
    by_contra! he
    have hb := (A.fixed (T.swap.paired_one (by omega) (t:=1) (s:=2)
      (by decide) (by decide) (by decide)).swap hh.ge).2
    have := (A.fixed (T.second_q (by omega) le_rfl P (by omega)) hh.ge).2
    omega
  subst d'
  refine ⟨rfl,?_⟩
  by_cases hr:S.climb k (fun r=>r=g ∨ r=h)
  · exact ⟨(A.fixed (T.swap.axis_two hr (t:=1) (s:=2) (by decide) (by decide)
      (by decide)).swap hh.ge).2,hr⟩
  obtain ⟨l,a,b,U⟩ := T.swap.stop hr
  have hu := T.swap.cap_bound U (A.on_grid hh k).swap (by decide)
  simp only [mul_zero,add_zero] at hu
  have hm : 3≤S.sl k x := by
    by_contra! he
    rw [show S.sl k x=2 by omega] at hu;norm_num at hu
  have ha : 2≤a := by
    by_contra! he
    have := mul_le_mul_of_nonneg_right (show a≤1 by omega) (show 0≤S.sl k x-2 by omega)
    omega
  have := (A.fixed (T.fourth U ha P (by omega)) hh.ge).2
  have := (A.fixed (T.swap.three U ha (t:=1) (s:=2)
    (by decide) (by decide) (by decide)).swap hh.ge).2
  omega
end Triangle

end Oda.Concrete.Smooth

