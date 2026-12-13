import Wide

/-! Weighted integral charge estimates. The distinguished minimum row may
have weight two, but all velocities there vanish. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I : Type*} [Fintype I] {d a r : I → ℤ} {u v : I → ℝ} {x y : ℝ}

theorem ticket (hd : ∀ i, 2 ≤ d i) (hu : ∀ i, 0 ≤ u i) (i : I) :
    (d i:ℝ)*u i ≤ value d u :=
  Finset.single_le_sum (f := fun j => (d j:ℝ)*u j)
    (fun j _ => mul_nonneg
      (by exact_mod_cast (show 0 ≤ d j by have := hd j; omega)) (hu j)) (Finset.mem_univ i)

theorem ticket3 (hd : ∀ i, 2 ≤ d i) (hu : ∀ i, 0 ≤ u i) {i : I} (hi : 3 ≤ d i) :
    3*u i ≤ value d u :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (3:ℝ) ≤ d i) (hu i)).trans (ticket hd hu i)

theorem single_neg (hd : ∀ i, 2 ≤ d i) (a : I → ℤ) {i : I} (hi : a i < 0) :
    d i ≤ neg d a := by
  have hp : ∀ j, 0 ≤ d j := fun j => by have := hd j; omega
  exact (le_mul_of_one_le_right (hp i) (show 1 ≤ max (-a i) 0 by omega)).trans
    (Finset.single_le_sum (f := fun j => d j * max (-a j) 0)
      (fun j _ => mul_nonneg (hp j) (le_max_right _ _)) (Finset.mem_univ i))

theorem debt3 (hd : ∀ i, 2 ≤ d i) (hb : ∀ i, 3 ≤ d i ∨ a i = 0)
    (ha : ∑ i, d i*a i = 1) : 3 ≤ neg d a := by
  by_cases h : ∃ i, a i < 0
  · obtain ⟨i,hi⟩ := h
    exact (show 3 ≤ d i by have := hb i; omega).trans (single_neg hd a hi)
  push Not at h
  have h₀ := lower2 (fun i => Or.inr (hd i)) ha
  have h₁ : neg d a = 0 := Finset.sum_eq_zero (fun i _ => by simp [h i])
  omega

theorem pay3 (hd : ∀ i, 2 ≤ d i) (hb : ∀ i, 3 ≤ d i ∨ a i = 0)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hx : 0 ≤ x)
    (he : ∀ i, v i = u i + x*(a i:ℝ)) (ha : ∑ i, d i*a i = 1) :
    3*x ≤ value d u := by
  have h : x*(neg d a:ℝ) ≤ value d u := by
    rw [neg,Int.cast_sum,Finset.mul_sum,value]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (charge_point (hu i) (hv i) (he i))
      (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega))
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast debt3 hd hb ha) hx) h

theorem velocity (he : ∀ i, v i = u i + x*(a i:ℝ) + y*(r i:ℝ))
    (ha : ∑ i, d i*a i = 1) (hr : ∑ i, d i*r i = 0) :
    value d v = value d u + x := by
  have e : value d v = value d u + x*((∑ i, d i*a i:ℤ):ℝ) + y*((∑ i, d i*r i:ℤ):ℝ) := by
    rw [value,value,Int.cast_sum,Int.cast_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [he,Int.cast_mul]
    ring
  simpa [ha,hr] using e

end Oda.Parity.Wall
