import Q2

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

namespace Atlas

theorem vanish (v : V) (k : Fin 4) (f : R4 →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ hull V, 0 ≤ f (x - embed v.val))
    (hk : 0 < f (embed (C.b v k))) {x : R4} (hx : x ∈ hull V)
    (he : f (x - embed v.val) = 0) :
    extend (C.q v k) (x - embed v.val) = 0 := by
  have hle : extend (C.q v k) (x - embed v.val) * f (embed (C.b v k)) ≤ 0 := by
    rw [← he, C.local_weights v f (x - embed v.val)]
    exact Finset.single_le_sum (f := fun j => extend (C.q v j) (x - embed v.val) * f (embed (C.b v j)))
      (fun j _ => mul_nonneg (C.positive v j hx) (C.nonneg v j f hf)) (Finset.mem_univ k)
  exact le_antisymm (le_of_mul_le_mul_right (by rwa [zero_mul]) hk) (C.positive v k hx)

theorem outward (w v : V) (j : Fin 4)
    (he : C.q w j v.val = C.q w j w.val) (x : R4) (hx : x ∈ hull V) :
    0 ≤ extend (C.q w j) (x - embed v.val) := by
  rw [map_sub, extend_at, he, ← extend_at, ← map_sub]
  exact C.positive w j hx

theorem positive_weight (w v : V) (j : Fin 4)
    (he : C.q w j v.val = C.q w j w.val) :
    ∃ k, 0 < extend (C.q w j) (embed (C.b v k)) := by
  by_contra! h
  have hz (k) := le_antisymm (h k) (C.nonneg v k _ (C.outward w v j he))
  have hh := C.local_weights v (extend (C.q w j)) (embed (C.b w j))
  simp only [hz, mul_zero, Finset.sum_const_zero, extend_at, C.unit_pair, ↓reduceIte] at hh
  norm_num at hh

end Atlas

end Oda.Concrete.Tangent

