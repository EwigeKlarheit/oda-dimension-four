import Speed
import Slow
import Boundary

/-! Minimum doubled depth two: close all cases admitting a width-two
facet, regardless of additional ties or other incident depths. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Band
open Oda.Parity Oda.Parity.Selling Oda.Parity.Selling.Realization Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4}
  {S : Smooth V I} {j : I} {z : L4} (H : S.Band z j)
include H
section Width
variable [Nonempty V] [Fintype (S.Nodes j)] [Nonempty (S.Nodes j)]

theorem slow (f : R4 →ₗ[ℝ] ℝ) (hf : standard.oddOn z f) (u : R4 →ₗ[ℝ] ℝ) :
    Slow (fun t : ℝ => width (S.center z j) (u + t • f)) := by
  obtain ⟨p,hp,rfl⟩ := hf
  let Z := S.center z j
  let U := fun t : ℝ => u + t • extend p
  refine ⟨cont_line _ _ _,?_,?_⟩
  · intro t
    obtain ⟨a,ha⟩ := H.exists_price (U t)
    change 0 ≤ width Z (U t)
    unfold Z; rw [← ha]
    let w := U t + a • S.normal j
    obtain ⟨v,hv⟩ := width_at (Y (V := V) z) w
    rw [← hv]
    change 0 ≤ w (doubled embed z (fun v : V => v.val) v)
    rw [vertex_cost (S.chart z) v]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg
      (by exact_mod_cast (show 0 ≤ S.D z i by have := H.deep i; omega))
      (coord_nonneg (S.chart z) hv.symm i))
  intro q
  obtain ⟨v,hv⟩ := width_at Z (U q)
  obtain ⟨k,hk⟩ := S.node_odd v p hp
  have eq (t) : width Z (U q) + (2*(k:ℝ)+1)*(t-q) = U t (Z v) := by
    rw [← hv]
    simp only [U,Z,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hk]
    ring
  refine ⟨k,fun t => (eq t).le.trans (width_le _ _ _),?_⟩
  intro x y hx hy hh
  have ex : width Z (U x) = U x (Z v) := hx.symm.trans (eq x)
  have ey : width Z (U y) = U y (Z v) := hy.symm.trans (eq y)
  obtain ⟨a,ha⟩ := H.exists_price (U x)
  obtain ⟨b,hb⟩ := H.exists_price (U y)
  have ax : width (Y (V := V) z) (U x + a • S.normal j) = (U x + a • S.normal j) (Z v) := by
    rw [ha.trans ex]
    simp [Z,H.node_zero]
  have ay : width (Y (V := V) z) (U y + b • S.normal j) = (U y + b • S.normal j) (Z v) := by
    rw [hb.trans ey]
    simp [Z,H.node_zero]
  have hs : extend p (Z v) = 1 := by rw [show extend p (Z v) = _ from hk,hh]; norm_num
  exact (H.charge_node v p hs u a b x y ax ay).trans ex.ge

theorem kernel_width (f : R4 →ₗ[ℝ] ℝ) (hf : standard.oddOn z f) :
    ∃ x : R4, S.normal j x = 0 ∧ (∀ i, |S.normal i x| ≤ S.D z i) ∧ 3 ≤ f x := by
  have hn : standard.oddOn z (-f) := by
    obtain ⟨p,⟨a,ha⟩,rfl⟩ := hf
    refine ⟨-p,⟨-a-1,?_⟩,(map_neg standard.ext p).symm⟩
    rw [AddMonoidHom.neg_apply,ha]
    ring
  let g := fun i : Option I => i.elim (S.normal j) S.normal
  let d := fun i : Option I => i.elim (0:ℝ) (fun i => (S.D z i:ℝ))
  have bound (v : S.Nodes j) (i) : g i (S.center z j v) ≤ d i := by
    cases i with
    | none => exact (H.node_zero v).le
    | some i =>
      obtain ⟨w,hw⟩ := width_at (Y (V := V) z) (S.normal i)
      exact (S.node_le v z (S.normal i)).trans (hw.ge.trans ((S.chart z).feasible w i))
  obtain ⟨x,hx,hh⟩ := lens (slow_endpoint (H.slow _ hn) (H.slow _ hf)) g d bound
  exact ⟨x,abs_nonpos_iff.mp (hx none),fun i => hx (some i),hh⟩

end Width

theorem split (hz : Site V 2 z) : Split V z := by
  classical
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  letI : Fintype (S.Nodes j) := Fintype.ofFinite _
  obtain ⟨_,a,_⟩ := H.maximize 0
  letI : Nonempty (S.Nodes j) := ⟨a⟩
  obtain ⟨L,hL⟩ := section_of_unit standard basis4 (S.dual _ _ (S.at_base j))
  have he : L.p z = 2 * (S.height j-1) := by
    rw [hL]
    have := H.low
    unfold D at this
    omega
  apply S.split_kernel L he hz
  rw [hL]
  exact H.kernel_width

end Oda.Concrete.Smooth.Band

