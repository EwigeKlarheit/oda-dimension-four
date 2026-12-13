import M287

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}

/-- The cone of rays through the polytope, based at x. -/
def rayCone (P : Set R4) (x : R4) : Set R4 :=
  {d | ∃ y ∈ P, ∃ t : ℝ, 0 ≤ t ∧ d = t • (y - x)}

/-- Nonnegative real span of an integral lattice basis. -/
def orthant (b : Module.Basis (Fin 4) ℤ L4) : Set R4 :=
  {d | ∃ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) ∧ d = ∑ j, c j • embed (b j)}

structure Atlas (V : Finset L4) where
  nonempty : V.Nonempty
  b : V → Module.Basis (Fin 4) ℤ L4
  chart : ∀ v : V, rayCone (hull V) (embed v.val) = orthant (b v)

namespace Atlas
variable (C : Atlas V)

def q (v : V) (j : Fin 4) : L4 →+ ℤ := ((C.b v).coord j).toAddMonoidHom

theorem unit_pair (v : V) (j k : Fin 4) :
    C.q v j (C.b v k) = if k = j then 1 else 0 := by
  change (C.b v).coord j (C.b v k) = _
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem site (v : V) : embed v.val ∈ hull V :=
  subset_convexHull ℝ _ ⟨v.val, v.property, rfl⟩

theorem coord (v : V) (j : Fin 4) (c : Fin 4 → ℝ) :
    extend (C.q v j) (∑ k, c k • embed (C.b v k)) = c j := by
  simp [map_sum, map_smul, extend_at, C.unit_pair]

theorem expansionZ (v : V) (x : L4) : ∑ j, C.q v j x • C.b v j = x :=
  (C.b v).sum_repr x

theorem expansionR (v : V) (x : R4) :
    ∑ j, extend (C.q v j) x • embed (C.b v j) = x := by
  rw [expansion x]
  simp only [map_sum, map_smul, Finset.sum_smul, smul_eq_mul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  have h := congrArg embed (C.expansionZ v (unit i))
  rw [map_sum] at h
  simpa only [extend_at, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (x i • ·) h

end Atlas

end Oda.Concrete.Tangent

