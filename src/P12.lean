import P11

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {a b c d k n r j p q u v f t : ℤ}

variable {X Y : ℤ}
namespace Test
variable (T : Test a b c d k X Y)
include T

theorem narrow
    (a01 : Upper T.h T.l T.s (-c) a 0)
    (a11 : Upper T.h T.l T.s (d-c) (a-b) 0)
    (hj : 1 ≤ j)
    (L : Lower T.u T.v T.f (d+c*(j*(b+d-1))) (-b-a*(j*(b+d-1))) (-j))
    (U : Upper T.h T.l T.s (d+c*(j*(b+d-1))) (-b-a*(j*(b+d-1))) (-j)) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=2 ∧ j=1 ∧ 3*(k-1)<2*Y := by
  have h := T.low_site (j:=j) (p:=0) (q:=0) (by omega) le_rfl le_rfl
    (by simpa using L)
  obtain ⟨_,_,he,hr⟩ := h
  have hw := he hj
  have opt := T.base.options hw
  have hc : c*(b+d-1)+1-d=1 := by
    rcases opt with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
  have h₁ := upper_join T.tall (by omega : 0 ≤ j) T.hi U
  have h₂ := upper_join T.tall (j:=0) le_rfl T.hi a01
  have h₃ := upper_join T.tall (j:=0) le_rfl T.hi a11
  obtain ⟨hy,hy',hk⟩ := T.bounds
  let n := X-1+(d-1)*(k-1)
  let r := Y-b*(k-1)
  let u := k-1-r
  have hn : 1 ≤ n := T.above
  have hu : 0 ≤ u := sub_nonneg.mpr hy'
  have hh : j*u < r := by unfold u r;linarith only [hr]
  have eq : r+u=k-1 := by unfold u;ring
  have hsv : T.h*((j+1)*n+j*(r+u)) < T.l*((j+1)*(u+1)) := by
    unfold u r n
    linear_combination h₁ - T.h*j*(k-1)*hc + T.l*j*(k-1)*hw
  have hη := eta_cut hj hu hn T.ph hh hsv
  have hp := T.ph
  have hq := T.pl
  rcases opt with ⟨ea,eb,ec,ed⟩|⟨ea,eb,ec,ed⟩
  · have e : T.h*(n-2*(k-1))+T.l*(r-1+2*(k-1))<0 := by
      unfold n r
      subst a;subst b;subst c;subst d
      linarith only [h₂]
    have h₄ := mul_le_mul_of_nonneg_right hη.1.le (show 0 ≤ 2*(k-1) by omega)
    have h₅ := mul_nonneg hq.le (show 0 ≤ r-1 by unfold r; omega)
    linarith only [e,h₄,h₅,mul_pos hp (show 0 < n by omega)]
  have eqj : j=1 := by
    by_contra! bad
    apply no_two (by omega : 2 ≤ j) hu hn hp hh (hη.2 (by omega))
    rw [eq]
    unfold n r
    subst a;subst b;subst c;subst d
    linarith only [h₃]
  refine ⟨ea,eb,ec,ed,eqj,?_⟩
  rw [eqj,eb] at hr
  omega

end Test

end LastForty

end Oda.Concrete.Smooth
