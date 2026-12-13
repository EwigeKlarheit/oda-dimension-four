import Q4

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

namespace Atlas

theorem dual_unique (w v : V) (j : Fin 4)
    (he : C.q w j v.val = C.q w j w.val) :
    ∃ k, C.q w j = C.q v k := by
  obtain ⟨k, hk⟩ := C.positive_weight w v j he
  refine ⟨k, ?_⟩
  have hl (x : L4) : C.q v k x = C.q w j x * C.q v k (C.b w j) := by
    conv_lhs => rw [← C.expansionZ w x]
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    · intro l _ hne
      rw [map_zsmul, C.transverse w v j k he hk l hne, smul_zero]
    · simp
  have hu := hl (C.b v k)
  rw [C.unit_pair, if_pos rfl] at hu
  have hn : 0 ≤ C.q w j (C.b v k) := by
    rw [extend_at] at hk
    exact_mod_cast hk.le
  have hc := Int.eq_one_of_mul_eq_one_right hn hu.symm
  rw [hc, one_mul] at hu
  apply AddMonoidHom.ext
  intro x
  rw [hl x, ← hu, mul_one]

/-- Index every distinct global support equation once, even if it is
visible in many vertex charts. -/
def pair (v : V) (j : Fin 4) : (L4 →+ ℤ) × ℤ := (- C.q v j, - C.q v j v.val)

def walls := Set.range (fun a : V × Fin 4 => C.pair a.1 a.2)

theorem finite : C.walls.Finite := Set.finite_range _

def wall (v : V) (j : Fin 4) : C.walls := ⟨C.pair v j, (v, j), rfl⟩

theorem active (v : V) (i : C.walls) (hi : i.val.1 v.val = i.val.2) :
    ∃ j, i = C.wall v j := by
  rcases i with ⟨_, ⟨⟨w, j⟩, rfl⟩⟩
  change - C.q w j v.val = - C.q w j w.val at hi
  obtain ⟨k, hk⟩ := C.dual_unique w v j (neg_injective hi)
  refine ⟨k, Subtype.ext ?_⟩
  change C.pair w j = C.pair v k
  unfold pair
  rw [← hi, hk]

end Atlas

end Oda.Concrete.Tangent

