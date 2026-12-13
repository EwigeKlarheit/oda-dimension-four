import H55

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable (S)

theorem speed_real (v : V) (p : L4 →+ ℤ) (d : L4) :
    p d = ∑ i, S.speed v p i * S.row i d := by
  have h := expand_row (S.chart 0) v (extend p) (embed d)
  simp only [coord,normal,extend_at] at h
  unfold speed;exact_mod_cast h

theorem speed_level (v : V) (p : L4 →+ ℤ) (z d : L4) :
    (∑ i, S.D z i * S.speed v p i) - 2 * (∑ i, S.speed v p i * (S.height i - S.row i d)) =
      2 * p d - p z := by
  rw [S.speed_real v p d,S.speed_real v p z,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold D;ring)

theorem speed_price (v : V) (p : L4 →+ ℤ) (z : L4) :
    (∑ i, S.D z i * S.speed v p i) = 2 * p v.val - p z := by
  have h : ∑ i, S.speed v p i * (S.height i - S.row i v.val) = 0 := by
    apply Finset.sum_eq_zero;intro i _
    by_cases hi : S.row i v = S.height i
    · rw [hi,sub_self,mul_zero]
    simp [speed,step,hi]
  simpa only [h,mul_zero,sub_zero] using S.speed_level v p z v

def deficit (v : V) (p : L4 →+ ℤ) (d : L4) :=
  ∑ i, S.speed v p i * (S.height i - S.row i d)

theorem deficit_eq (v : V) (p : L4 →+ ℤ) (d : L4) :
    S.deficit v p d = p v.val - p d := by
  have := S.speed_level v p 0 d
  rw [S.speed_price] at this;unfold deficit;omega

def correction (z : L4) :=
  ∃ (i : I) (b : ℤ) (c : I → ℤ), S.D z i ≤ 4 ∧ 2 ≤ b ∧ c i = -b ∧
    (∀ j, j ≠ i → 0 ≤ c j) ∧ (∀ d : L4, ∑ j, c j * (S.height j - S.row j d) = 1) ∧
    ∑ j, S.D z j * c j = 2

end Oda.Concrete.Smooth

