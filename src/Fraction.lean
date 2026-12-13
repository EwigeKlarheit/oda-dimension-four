import Weak

/-! Integral breakpoints of the negative-part cost for unit incidence.
Interpolate only between the two integer lifts bracketing the actual lift. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I : Type*} [Fintype I] {d a b r : I → ℤ} {u v : I → ℝ} {x y : ℝ}

theorem affine_charge {u v : ℝ} {i j : ℤ} (hi : |j-i| ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : v = u + x*(i:ℝ) + y*(j:ℝ)) :
    x*((max (-i) 0 : ℤ):ℝ) + y*((max (-j) 0 : ℤ):ℝ) ≤ u := by
  rw [abs_le] at hi
  by_cases h : i ≤ 0 ∧ j ≤ 0
  · rw [max_eq_left (show 0 ≤ -i by omega),max_eq_left (show 0 ≤ -j by omega),
      Int.cast_neg,Int.cast_neg]
    linarith
  simpa [max_eq_right (show -i ≤ 0 by omega),max_eq_right (show -j ≤ 0 by omega)] using hu

theorem affine_pay (hd : ∀ i, d i = 0 ∨ 2 ≤ d i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hj : ∀ i, |b i - a i| ≤ 1)
    (he : ∀ i, v i = u i + x*(a i:ℝ) + y*(b i:ℝ))
    (ha : ∑ i, d i*a i = 1) (hb : ∑ i, d i*b i = 1) :
    2*(x+y) ≤ value d u := by
  apply le_trans (b := x*(neg d a:ℝ) + y*(neg d b:ℝ))
  · rw [mul_add,mul_comm 2 x,mul_comm 2 y]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast lower2 hd ha) hx)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast lower2 hd hb) hy)
  rw [neg,neg,Int.cast_sum,Int.cast_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,value]
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul,Int.cast_mul,mul_left_comm x,mul_left_comm y,← mul_add]
  exact mul_le_mul_of_nonneg_left (affine_charge (hj i) (hu i) (hv i) (he i))
    (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega))

theorem lifted_pay (hd : ∀ i, d i = 0 ∨ 2 ≤ d i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, |r i| ≤ 1) (hz : ∑ i, d i*r i = 0)
    (he : ∀ i, v i = u i + x*(a i:ℝ) + y*(r i:ℝ))
    (ha : ∑ i, d i*a i = 1) :
    2*x ≤ value d u := by
  rcases le_or_gt x 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans
      (Finset.sum_nonneg fun i _ => mul_nonneg
        (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega)) (hu i))
  let k := ⌊y/x⌋
  let t := y-x*(k:ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (by
    rw [mul_comm]; exact (le_div_iff₀ h).mp (Int.floor_le _))
  have ht' : 0 ≤ x-t := by
    have hs := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (y/x))
    change y < ((k:ℝ)+1)*x at hs
    unfold t
    linarith
  let b := fun (n : ℤ) i => a i+n*r i
  have hb (n) : ∑ i, d i*b n i = 1 := by
    simp only [b,mul_add,Finset.sum_add_distrib,ha]
    have hf : (∑ i, d i*(n*r i)) = n*(∑ i, d i*r i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    rw [hf,hz,mul_zero,add_zero]
  have hi (i) : |b (k+1) i - b k i| ≤ 1 := by
    rw [show b (k+1) i - b k i = r i by dsimp [b]; ring]
    exact hr i
  have ee (i) : v i = u i + (x-t)*(b k i:ℝ) + t*(b (k+1) i:ℝ) := by
    rw [he]
    dsimp [b,t]
    push_cast
    ring
  simpa using affine_pay hd hu hv ht' ht hi ee (hb k) (hb (k+1))

end Oda.Parity.Wall

