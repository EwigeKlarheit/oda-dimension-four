import Tangent

/-! One unit-slope run on the first section. The endpoint prices lift
both objectives back to the original smooth polytope. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  (S : Smooth V I) {j : I} {z : L4} {u U : R4 →ₗ[ℝ] ℝ} {p : L4 →+ ℤ}
  {a b E x : ℝ} {v : V}

structure Quote (z : L4) (v : V) (U : R4 →ₗ[ℝ] ℝ) (E : ℝ) : Prop where
  top : width (Y (V := V) z) U = E
  hit : U (Y z v) = E
  -- Explicit S in the type, to use dot-notation below.
  feasible : ∀ i, S.normal i (Y z v) ≤ S.D z i

structure Unique (z : L4) (j : I) : Prop extends S.Ground z j where
  other : ∀ i, i ≠ j → 3 ≤ S.D z i

def Ride (z : L4) (j : I) (u : R4 →ₗ[ℝ] ℝ) (p : L4 →+ ℤ) (E x : ℝ) : Prop :=
  ∃ (v : S.First j) (a b : ℝ),
    u (S.Z z j v) = E ∧ extend p (S.Z z j v) = 1 ∧
    width (Y (V := V) z) (u + a • S.normal j) = E ∧
    width (Y (V := V) z) (u + x • extend p + b • S.normal j) = E+x

namespace Quote
variable {S} (Q : S.Quote z v U E)
include Q
omit [Fintype I] in
theorem max : width (Y (V := V) z) U = U (Y z v) := Q.top.trans Q.hit.symm

theorem nn : ∀ i, 0 ≤ coord embed S.step v U i := coord_nonneg (S.chart z) Q.max

theorem cost : value (S.D z) (coord embed S.step v U) = E :=
  (vertex_cost (S.chart z) v U).symm.trans Q.hit

theorem flat {w : V} (hw : U (Y z w) = E) (i : I) (hi : S.row i w ≠ S.height i) :
    U (embed (S.step v i)) = 0 := by
  have h := congrFun (coord_agree (S.chart z) Q.max (Q.top.trans hw.symm)) i
  simpa [coord,step,hi] using h

end Quote

namespace Ground
variable {S} (H : S.Ground z j)
include H

omit [Fintype I] in
theorem quotes (w : S.First j) (a : ℝ) (he : u (S.Z z j w) = E)
    (hw : width (Y (V := V) z) (u + a • S.normal j) = E) :
    S.Quote z w.val (u + a • S.normal j) E := by
  have h : width (Y (V := V) z) (u + a • S.normal j) =
      (u + a • S.normal j) (S.Z z j w) := by simp [hw,he,H.Z_zero]
  exact ⟨hw,(S.Z_max w z _ h).symm.trans hw,fun i => by
    have hi := S.on_vertex i w.val
    simp only [Y,doubled,normal,map_add,map_sub,extend_at,D]
    exact_mod_cast (show S.row i w.val + S.row i w.val - S.row i z ≤
      2*S.height i - S.row i z by omega)⟩

end Ground

end Oda.Concrete.Smooth
