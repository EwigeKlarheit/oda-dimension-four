import P10

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {a b c d k n r j p q u v f t : ℤ}

/-- Ratio-free version of (151). The j ≥ 2 case yields 2η>3 directly,
without expanding the final polynomial in j. Here r=k−m, u=m−1. -/
theorem eta_cut (hj : 1 ≤ j) (hu : 0 ≤ u) (hn : 1 ≤ n) (hp : 0 < p)
    (hr : j*u < r) (he : p*((j+1)*n+j*(r+u)) < q*((j+1)*(u+1))) :
    p < q ∧ (2 ≤ j → 3*p < 2*q) := by
  have hu' := le_mul_of_one_le_left hu hj
  have hn' := le_mul_of_one_le_right (show 0 ≤ j+1 by omega) hn
  have lt : (j+1)*(u+1) < (j+1)*n+j*(r+u) := by
    have h := mul_le_mul_of_nonneg_left (show u+1 ≤ r by omega) (by omega : 0 ≤ j)
    linarith only [hn',h,hu',hj,hu]
  have h₀ := mul_pos (show 0 < j+1 by omega) (show 0 < u+1 by omega)
  have cut := mul_lt_mul_of_pos_left lt hp
  refine ⟨lt_of_mul_lt_mul_right (cut.trans he) h₀.le,fun h₂ => ?_⟩
  have h₁ : 2*u+1 ≤ r := by
    have := mul_le_mul_of_nonneg_right h₂ hu;omega
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ j)
  have h₄ : 3*((j+1)*(u+1)) ≤ 2*((j+1)*n+j*(r+u)) := by
    linarith only [h₂,h₃,hu',hn']
  have h₅ := mul_le_mul_of_nonneg_left h₄ hp.le
  apply lt_of_mul_lt_mul_right _ h₀.le
  linarith only [he,h₅]

/-- At j ≥ 2 the top test over 11 instead forces 2η ≤ 3. -/
theorem no_two (hj : 2 ≤ j) (hu : 0 ≤ u) (hn : 1 ≤ n) (hp : 0 < p)
    (hr : j*u < r) (ht : 3*p < 2*q) (he : p*(n-(r+u))+q*(r-1) < 0) : False := by
  have h₁ : 2*u+1 ≤ r := by
    have := mul_le_mul_of_nonneg_right hj hu;omega
  have h₂ := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ r-1 by omega)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₄ := le_mul_of_one_le_right hp.le hn
  linarith only [h₂,h₃,h₄,he]

end LastForty

end Oda.Concrete.Smooth
