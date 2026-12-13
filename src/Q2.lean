import Q1

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

namespace Atlas

theorem ray (v : V) (j : Fin 4) :
    embed (C.b v j) ∈ rayCone (hull V) (embed v.val) := by
  rw [C.chart]
  exact ⟨fun k => if k = j then 1 else 0, fun k => by dsimp only; split <;> simp, by simp⟩

theorem positive (v : V) (j : Fin 4) {x : R4} (hx : x ∈ hull V) :
    0 ≤ extend (C.q v j) (x - embed v.val) := by
  have h : x - embed v.val ∈ rayCone (hull V) (embed v.val) :=
    ⟨x, hx, 1, by norm_num, by simp⟩
  rw [C.chart] at h
  obtain ⟨c, hc, e⟩ := h
  rw [e, C.coord]
  exact hc j

theorem nonneg (v : V) (j : Fin 4) (f : R4 →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ hull V, 0 ≤ f (x - embed v.val)) :
    0 ≤ f (embed (C.b v j)) := by
  obtain ⟨x, hx, t, ht, he⟩ := C.ray v j
  rw [he, map_smul, smul_eq_mul]
  exact mul_nonneg ht (hf x hx)

theorem local_weights (v : V) (f : R4 →ₗ[ℝ] ℝ) (x : R4) :
    f x = ∑ j, extend (C.q v j) x * f (embed (C.b v j)) := by
  conv_lhs => rw [← C.expansionR v x]
  simp only [map_sum, map_smul, smul_eq_mul]

end Atlas

end Oda.Concrete.Tangent

