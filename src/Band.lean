import Edges

/-! Finite support of the middle section of an actual width-two band.
A node is either an original middle vertex, or the middle of an edge
connecting the two extremes. No extra edge list or incidence is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} (S : Smooth V I)
def level (j : I) (v : V) : ℤ := S.height j - S.row j v
def Y (z : L4) := doubled embed z (fun v : V => v.val)
def node (j : I) (v : V) : Prop :=
  S.level j v = 1 ∨ S.level j v = 0 ∧ ∃ w : V, w.val = v.val + (2:ℤ) • S.step v j
abbrev Nodes (j : I) := {v : V // S.node j v}
def center (z : L4) (j : I) (v : S.Nodes j) : R4 :=
  Y (V := V) z v.val + (2:ℝ) • embed (S.step v.val j)

structure Band (z : L4) (j : I) : Prop where
  deep : ∀ i, 2 ≤ S.D z i
  low : S.D z j = 2
  bound : ∀ v, S.level j v ≤ 2
  high : ∃ v, S.level j v = 2

theorem level_nonneg (j : I) (v : V) : 0 ≤ S.level j v :=
  sub_nonneg.mpr (S.on_vertex j v)

theorem level_zero (j : I) (v : V) : S.level j v = 0 ↔ S.row j v = S.height j :=
  sub_eq_zero.trans eq_comm

theorem no_step (j : I) (v : V) (h : S.level j v = 1) : S.step v j = 0 :=
  if_neg (mt (S.level_zero j v).mpr (by omega))

theorem advance_Y {v w : V} {s : L4} {k : ℤ} (he : w.val = v.val + k • s)
    (z : L4) (u : R4 →ₗ[ℝ] ℝ) :
    u (Y z w) = u (Y z v) + 2*(k:ℝ) * u (embed s) := by
  simp only [Y,doubled,he,map_add,map_sub,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,map_smul,smul_eq_mul]
  ring

theorem middle {j : I} (v : S.Nodes j) (z : L4)
    (h : S.level j v.val = 1) : S.center z j v = Y z v.val := by
  simp [center,S.no_step j _ h]

theorem midpoint {j : I} (v : S.Nodes j) (z : L4) (w : V)
    (he : w.val = v.val.val + (2:ℤ) • S.step v.val j) (u : R4 →ₗ[ℝ] ℝ) :
    2*u (S.center z j v) = u (Y z v.val) + u (Y z w) := by
  rw [advance_Y he,center,map_add,map_smul,smul_eq_mul]
  push_cast
  ring

theorem node_le [Nonempty V] {j : I} (v : S.Nodes j) (z : L4) (u : R4 →ₗ[ℝ] ℝ) :
    u (S.center z j v) ≤ width (Y (V := V) z) u := by
  rcases v.property with h|⟨_,w,he⟩
  · rw [S.middle v z h]
    exact width_le _ _ _
  linarith [S.midpoint v z w he u,width_le (Y z) u v.val,width_le (Y z) u w]

theorem node_max [Nonempty V] {j : I} (v : S.Nodes j) (z : L4) (u : R4 →ₗ[ℝ] ℝ)
    (hu : width (Y (V := V) z) u = u (S.center z j v)) :
    width (Y (V := V) z) u = u (Y z v.val) := by
  rcases v.property with h|⟨_,w,he⟩
  · exact hu.trans (congrArg u (S.middle v z h))
  linarith [S.midpoint v z w he u,width_le (Y z) u v.val,width_le (Y z) u w]

namespace Band
variable {S} {j : I} {z : L4} (H : S.Band z j)
include H

theorem level_eval (v : V) : S.normal j (Y z v) = 2 - 2*(S.level j v:ℝ) := by
  have hh : (2:ℝ)*(S.height j:ℝ) - (S.row j z:ℝ) = 2 := by
    exact_mod_cast H.low
  simp only [normal,Y,doubled,map_add,map_sub,extend_at,level,Int.cast_sub]
  linarith

theorem node_zero (v : S.Nodes j) : S.normal j (S.center z j v) = 0 := by
  rcases v.property with h|⟨h,_⟩
  · rw [S.middle v z h,H.level_eval,h]
    norm_num
  rw [center,map_add,map_smul,smul_eq_mul,H.level_eval,h,
    S.at_step _ j ((S.level_zero j _).mp h)]
  norm_num

theorem step_bound [Fintype I] (v : V) (h : S.level j v = 1) (i : I) :
    |S.row j (S.step v i)| ≤ 1 := by
  by_cases hi : S.row i v = S.height i
  · obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i hi
    have he : S.level j w = 1 - k*S.row j (S.step v i) := by
      unfold level at h ⊢
      rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
      omega
    rw [abs_le]
    have h₁ := S.level_nonneg j w
    have h₂ := H.bound w
    constructor
    · by_contra! hx
      nlinarith
    · by_contra! hx
      nlinarith
  simp [step,hi]

end Band
end Oda.Concrete.Smooth

