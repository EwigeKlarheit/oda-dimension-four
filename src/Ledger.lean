import Hike

/-! Read off the actual unit-slope witnesses on both sides. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  {S : Smooth V I} {j : I} {z : L4} [Fintype (S.First j)] [Nonempty (S.First j)]

namespace Ground
variable (H : S.Ground z j)
include H

theorem width_nonneg (u : R4 →ₗ[ℝ] ℝ) : 0 ≤ width (S.Z z j) u := by
  obtain ⟨a,ha⟩ := H.exists_price u
  rw [← ha]
  let w := u + a • S.normal j
  obtain ⟨v,hv⟩ := width_at (Y (V := V) z) w
  rw [← hv]
  change 0 ≤ w (doubled embed z (fun v : V => v.val) v)
  rw [vertex_cost (S.chart z) v]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg
    (by exact_mod_cast (show 0 ≤ S.D z i by have := H.deep i; omega))
    (coord_nonneg (S.chart z) hv.symm i))

theorem hike (p : L4 →+ ℤ) (hp : ∃ k, p z = 2*k+1) (u : R4 →ₗ[ℝ] ℝ) :
    Hike (fun t : ℝ => width (S.Z z j) (u + t • extend p))
      (fun x y => S.Ride z j (u + x • extend p) p (width (S.Z z j) (u+x • extend p)) (y-x)) := by
  let Z := S.Z z j
  let U := fun t : ℝ => u + t • extend p
  refine ⟨cont_line _ _ _,?_⟩
  intro q
  obtain ⟨v,hv⟩ := width_at Z (U q)
  obtain ⟨k,hk⟩ := S.Z_odd v p hp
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
  have hs : extend p (Z v) = 1 := by rw [show extend p (Z v) = _ from hk,hh]; norm_num
  refine ⟨v,a,b,ex.symm,hs,ha,?_⟩
  have hu : U x + (y-x) • extend p = U y := by
    unfold U
    rw [add_assoc,← add_smul,add_sub_cancel]
  rw [hu,hb]
  change width Z (U y) = width Z (U x) + (y-x)
  rw [ex,ey,← hu,LinearMap.add_apply,LinearMap.smul_apply,hs,smul_eq_mul,mul_one]

theorem slope_one (p : L4 →+ ℤ) (hp : ∃ k, p z = 2*k+1) (u : R4 →ₗ[ℝ] ℝ)
    (T : ℝ) (ht : 0 ≤ T)
    (hm : ∀ t ∈ Set.Icc 0 T, width (S.Z z j) u ≤ width (S.Z z j) (u + t • extend p)) :
    ∃ x, width (S.Z z j) u + 3*T ≤ width (S.Z z j) (u + T • extend p) + 2*x ∧
      (x = 0 ∨ 0 < x ∧ S.Ride z j u p (width (S.Z z j) u) x) := by
  simpa using budget_hike (H.hike p hp u) ht (by simpa using hm)

end Ground

namespace Unique
variable (H : S.Unique z j)
include H

theorem endpoint (f : R4 →ₗ[ℝ] ℝ) (hf : standard.oddOn z f)
    (u : R4 →ₗ[ℝ] ℝ) : 3 ≤ width (S.Z z j) u + width (S.Z z j) (u+f) := by
  obtain ⟨p,hp,rfl⟩ := hf
  change 3 ≤ width (S.Z z j) u + width (S.Z z j) (u+extend p)
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (cont_line (S.Z z j) u (extend p)).continuousOn
  have hm : ∀ t ∈ Set.Icc (0:ℝ) 1, width (S.Z z j) (u + q • extend p) ≤
      width (S.Z z j) (u + t • extend p) := fun _ ht => hmin ht
  have hn : ∃ k, (-p) z = 2*k+1 := by
    obtain ⟨a,ha⟩ := hp
    refine ⟨-a-1,?_⟩
    rw [AddMonoidHom.neg_apply,ha]
    ring
  obtain ⟨y,hl,hl'⟩ := H.slope_one (-p) hn (u+q • extend p) q hq.1 (by
    intro t ht
    rw [map_neg,smul_neg,add_assoc,← sub_eq_add_neg,← sub_smul q t (extend p)]
    exact hm (q-t) ⟨by linarith [ht.2],by linarith [ht.1,hq.2]⟩)
  obtain ⟨x,hr,hr'⟩ := H.slope_one p hp (u+q • extend p) (1-q) (sub_nonneg.mpr hq.2) (by
    intro t ht
    simp only [add_assoc,← add_smul]
    exact hm (q+t) ⟨by linarith [ht.1,hq.1],by linarith [ht.2]⟩)
  simp only [map_neg,smul_neg,add_neg_cancel_right] at hl
  rw [add_assoc,← add_smul,add_sub_cancel,one_smul] at hr
  linarith [H.paired (H.width_nonneg _) hr' hl']

end Unique
end Oda.Concrete.Smooth
