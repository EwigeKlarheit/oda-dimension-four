import Q5

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

namespace Atlas

theorem supporting (v : V) (j : Fin 4) {x : R4} (hx : x ∈ hull V) :
    extend (C.pair v j).1 x ≤ (C.pair v j).2 := by
  have h := C.positive v j hx
  rw [map_sub, extend_at] at h
  change extend (-C.q v j) x ≤ ((-C.q v j v.val : ℤ) : ℝ)
  rw [map_neg, LinearMap.neg_apply, Int.cast_neg, neg_le_neg_iff]
  exact sub_nonneg.mp h

theorem membership (x : R4) :
    x ∈ hull V ↔ ∀ i : C.walls, extend i.val.1 x ≤ i.val.2 := by
  constructor
  · rintro hx ⟨_, ⟨⟨v, j⟩, rfl⟩⟩
    exact C.supporting v j hx
  intro hx
  by_contra hn
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (((V.finite_toSet).image embed4).isCompact_convexHull ℝ).isClosed hn
  obtain ⟨p, hp, hm⟩ := V.exists_max_image (fun a => f (embed a)) C.nonempty
  let v : V := ⟨p, hp⟩
  have hs : hull V ⊆ {y | f.toLinearMap y ≤ f (embed v.val)} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro _ ⟨y, hy, rfl⟩
    exact hm y hy
  have hc (j : Fin 4) : 0 ≤ extend (C.q v j) (x - embed v.val) := by
    have hw := hx (C.wall v j)
    change extend (-C.q v j) x ≤ ((-C.q v j v.val : ℤ) : ℝ) at hw
    rw [map_neg, LinearMap.neg_apply, Int.cast_neg, neg_le_neg_iff] at hw
    rw [map_sub, extend_at]
    exact sub_nonneg.mpr hw
  have hbound : 0 ≤ (- f.toLinearMap) (x - embed v.val) := by
    rw [C.local_weights v (- f.toLinearMap) (x - embed v.val)]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (C.nonneg v j _ ?_)
    intro y hy
    rw [LinearMap.neg_apply, map_sub, neg_nonneg]
    exact sub_nonpos.mpr (hs hy)
  rw [LinearMap.neg_apply, map_sub, neg_nonneg] at hbound
  exact ((hu _ (site v)).trans hf).not_ge (sub_nonpos.mp hbound)

end Atlas

end Oda.Concrete.Tangent

