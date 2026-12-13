import J5

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Tariff
variable {d : I → ℤ} {i : I} (hd : ∀ i, 3 ≤ d i)

include hd
theorem paid (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, v i = u i + x*(a i:ℝ)) : x*(neg d a:ℝ) ≤ value d u := by
  rw [neg,Int.cast_sum,Finset.mul_sum,value]
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (charge_point (hu i) (hv i) (he i))
    (by exact_mod_cast (show 0 ≤ d i by have := hd i;omega))

theorem add_pay (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (he : ∀ j, v j = u j + x*(a j:ℝ)) (c : ℝ)
    (hi : x*((max (-a i) 0:ℤ):ℝ) + c ≤ u i) :
    x*(neg d a:ℝ) + (d i:ℝ)*c ≤ value d u := by
  classical
  rw [neg,Int.cast_sum,Finset.mul_sum,value]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv => rhs;rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [add_assoc]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    rw [Int.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (charge_point (hu j) (hv j) (he j))
      (by exact_mod_cast (show 0 ≤ d j by have := hd j;omega))
  rw [Int.cast_mul,mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left hi (by exact_mod_cast (show 0 ≤ d i by have := hd i;omega))

theorem single (hi : 0 < a i) : d i * a i ≤ pos d a := by
  have hp : ∀ j, 0 ≤ d j * max (a j) 0 :=
    fun j => mul_nonneg (by have := hd j;omega) (le_max_right _ _)
  simpa only [max_eq_left hi.le] using Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j => d j * max (a j) 0) (fun j _ => hp j) (Finset.mem_univ i)

theorem dual {j : I} (hi : 0 < a i) (hj : 0 < a j) (hne : i ≠ j) :
    d i * a i + d j * a j ≤ pos d a := by
  classical
  let c := fun l => d l * max (a l) 0
  have hp : ∀ l, 0 ≤ c l := fun l => mul_nonneg (by have := hd l;omega) (le_max_right _ _)
  have hle := Finset.single_le_sum (f:=c) (fun l _ => hp l)
    (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩)
  have he : (∑ l ∈ Finset.univ.erase j, c l) + c j = pos d a :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  rw [←he];apply add_le_add
  · simpa only [c,max_eq_left hi.le] using hle
  simp only [c,max_eq_left hj.le,le_refl]
end Tariff

end Oda.Concrete.Smooth

