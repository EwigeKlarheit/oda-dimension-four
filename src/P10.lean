import P9

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {a b c d k n r j p q u v f t : ℤ}

variable {X Y : ℤ}

/-- Information at the site v and at the contact 10. -/
structure Test (a b c d k X Y : ℤ) where
  base : Basis a b c d
  tall : 1 ≤ k
  above : 0 < X - 1 + (d-1)*(k-1)
  u : ℤ
  v : ℤ
  f : ℤ
  h : ℤ
  l : ℤ
  s : ℤ
  pu : 0 < u
  pv : 0 < v
  ph : 0 < h
  pl : 0 < l
  lo : Lower u v f X Y k
  hi : Upper h l s X Y k
  lo10 : Lower u v f d (-b) 0
  hi10 : Upper h l s d (-b) 0

namespace Test

variable (T : Test a b c d k X Y)
include T

theorem bounds :
    0 < Y-b*(k-1) ∧ Y-b*(k-1) ≤ k-1 ∧ 2 ≤ k := by
  have hn := T.above
  have h := lower_join T.pu T.pv T.tall (j:=0) le_rfl T.lo T.lo10
    (by linarith only [hn])
  have g := upper_join T.tall (j:=0) le_rfl T.hi T.hi10
  have ht : Y-b*(k-1) ≤ k-1 := by
    by_contra! hg
    have hv := mul_nonneg T.pl.le (show 0 ≤ Y-b*(k-1)-k by omega)
    have hu := mul_pos T.ph hn
    linarith only [hu,hv,g]
  have p : 0 < Y-b*(k-1) := by linarith only [h]
  exact ⟨p,ht,by omega⟩

theorem low_site (hj : 0 ≤ j) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (g : Lower T.u T.v T.f (d*(1+p)+c*(j*(b+d-1)+q))
      (-b*(1+p)-a*(j*(b+d-1)+q)) (-j)) :
    p=0 ∧ q=0 ∧ (0 < j → a*(b+d-1)-b=1) ∧
      j*(k-1) < (1+j)*(Y-b*(k-1)) := by
  have hk := T.tall
  have hw := T.base.width
  have he : 0 ≤ (1+j)*(X-1)+(k-1)*(d*(1+p)+c*(j*(b+d-1)+q)-1) := by
    have he := mul_nonneg (show 0 ≤ k-1 by omega)
      (add_nonneg (add_nonneg
        (mul_nonneg hj (show 0 ≤ c*(b+d-1)+1-d by omega))
        (mul_nonneg (by have := T.base.D;omega : 0 ≤ d) hp))
        (mul_nonneg (by have := T.base.C;omega : 0 ≤ c) hq))
    have hu := mul_pos (show 0 < 1+j by omega) T.above
    linarith only [he,hu]
  have hm := lower_join T.pu T.pv hk hj T.lo g he
  have h₁ : (k-1)*(j*(a*(b+d-1)-b)+b*p+a*q) < (1+j)*(Y-b*(k-1)) := by
    linarith only [hm]
  obtain ⟨_,hr,hk'⟩ := T.bounds
  have h₂ : j*(a*(b+d-1)-b)+b*p+a*q ≤ j := by
    by_contra! h
    have hv := mul_le_mul_of_nonneg_left
      (show 1+j ≤ j*(a*(b+d-1)-b)+b*p+a*q by omega) (show 0 ≤ k-1 by omega)
    have hu := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+j by omega)
    linarith only [h₁,hv,hu]
  have ha := le_mul_of_one_le_left hp T.base.B
  have hb := le_mul_of_one_le_left hq T.base.A
  have hc := le_mul_of_one_le_right hj hw.2
  refine ⟨by omega,by omega,fun hj' => ?_,?_⟩
  · by_contra! hn
    have := le_mul_of_one_le_left (show 0 ≤ a*(b+d-1)-b-1 by omega) hj'
    rw [mul_sub j _ 1,mul_one] at this; omega
  have eq : j*(a*(b+d-1)-b)+b*p+a*q=j := by omega
  rw [eq,mul_comm] at h₁
  exact h₁

end Test

end LastForty

end Oda.Concrete.Smooth
