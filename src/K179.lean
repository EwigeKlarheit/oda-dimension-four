import K178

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
theorem make_curtain (hz:S.Near z i j) (ha:0≤a) (hc:1≤c)
    (hp:¬S.Pos i j h k 1 2 2 0) :
    r*a≤c ∧ ∃ n, S.Curtain i j h k g l n ∧ S.D z h+1≤n*S.D z k := by
  rcases ha.eq_or_lt with e|e
  · subst a
    exact ⟨by rw [mul_zero];omega,B.weak_curtain hz hc (fun hu=>hp (B.x_weak hc hu))⟩
  obtain ⟨y,hy,hi,hj,hh,hk⟩:=B.unit_x ha hc
  obtain ⟨w,f,n,_,W⟩:=B.base.roll.cap (fun hr=>hp (B.x_second e hc hr))
    hy hh hk (by omega) hy hh hk (by omega)
  exact ⟨B.cap_bound W,n,B.curtain W,W.cost hz.high⟩

theorem negative_combined (hz:S.Near z i j) (F:S.Final i j) (ha:0≤a)
    (hc:1≤c) (hr:r*a≤c) (he:c+d'≤0) : 0≤b ∧ c=1 ∧ d'= -1 ∧ r≤1 := by
  have hp:=B.positive hz
  have hc' := B.swap.coeff
  have hr' := B.rate
  by_cases hb:b<0
  · have eb:b= -1 := by omega
    have := B.minus_bound eb
    have := le_mul_of_one_le_right hr' (show 1≤a by omega)
    have ha':a=1 := by
      by_contra! h'
      have := mul_le_mul_of_nonneg_left (show 2≤a by omega) hr'
      omega
    subst a;subst b
    exact False.elim (B.no_triple F (by omega))
  have h₁:=mul_nonneg hr' (show 0≤b by omega)
  have h₂:=le_mul_of_one_le_right hr' (show 1≤a+b by omega)
  rw [mul_add] at h₂
  omega

theorem x_unique (hz:S.Near z i j) (A:S.Tight z i j h m x) (ha:0≤a)
    (hh:1≤S.sl h x) (hk:S.sl k x=0) (W:S.Curtain i j h k g l n)
    (hn:S.D z h+1≤n*S.D z k) : c+d'≤0 := by
  have hu:0≤a+b := by have := B.positive hz;have := B.swap.coeff;omega
  have he:0≤n := (pos_of_mul_pos_left (show 0<n*S.D z k by have :=hz.high h;omega)
    (show 0≤S.D z k by have :=hz.high k;omega)).le
  by_contra! H
  have := (A.fixed (B.lift_curtain (s:=2) W (by decide) (by decide) (by omega)
    (by omega) (by omega)) hh).2
  omega
end Bend

end Oda.Concrete.Smooth

