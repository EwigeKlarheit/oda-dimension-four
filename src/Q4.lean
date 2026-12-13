import Q3

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

namespace Atlas

/-- Active global rows must be among the local dual-basis rows. First, a
positive coefficient forces its local row to vanish on the entire exposed
face. This applies in particular along every transverse ray at w. -/
theorem transverse (w v : V) (j k : Fin 4)
    (he : C.q w j v.val = C.q w j w.val)
    (hk : 0 < extend (C.q w j) (embed (C.b v k))) (l : Fin 4) (hl : l ≠ j) :
    C.q v k (C.b w l) = 0 := by
  let f := extend (C.q w j)
  let g := extend (C.q v k)
  have hz : f (embed w.val - embed v.val) = 0 := by
    simp [f, extend_at, he]
  have hw : g (embed w.val - embed v.val) = 0 :=
    C.vanish v k f (C.outward w v j he) hk (site w) hz
  have hfx : f (embed (C.b w l)) = 0 := by simp [f, extend_at, C.unit_pair, hl]
  obtain ⟨x, hx, t, ht, hr⟩ := C.ray w l
  have goal : g (embed (C.b w l)) = 0 := by
    by_cases hzero : t = 0
    · rw [hr, hzero, zero_smul, map_zero]
    rw [hr, map_smul, smul_eq_mul] at hfx ⊢
    have hdiff := (mul_eq_zero.mp hfx).resolve_left hzero
    have hm : f (x - embed v.val) = 0 := by
      rw [← sub_add_sub_cancel x (embed w.val) (embed v.val), map_add, hdiff, hz, zero_add]
    have hmx : g (x - embed v.val) = 0 := C.vanish v k f (C.outward w v j he) hk hx hm
    rw [← sub_sub_sub_cancel_right x (embed w.val) (embed v.val), map_sub, hmx, hw, sub_zero, mul_zero]
  simpa only [g, extend_at, Int.cast_eq_zero] using goal

end Atlas

end Oda.Concrete.Tangent

