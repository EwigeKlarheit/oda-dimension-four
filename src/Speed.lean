import Price
import Fraction

/-! Lift the endpoint objectives at a maximizing node. At a middle vertex
the price difference is real with unit-incidence velocities. At a crossing
the two prices are determined by the vertical edge, giving an integral lift. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  (S : Smooth V I) {j : I} {z : L4}

def speed (v : V) (p : L4 →+ ℤ) (i : I) := -p (S.step v i)

omit [Nonempty V] in
theorem price_speed (v : V) (p : L4 →+ ℤ) (z : L4) :
    ((∑ i, S.D z i*S.speed v p i:ℤ):ℝ) = extend p (Y z v) := by
  rw [Y,vertex_cost (S.chart z) v]
  simp only [value,coord,extend_at,speed,Int.cast_sum,Int.cast_mul,Int.cast_neg]

omit [Fintype I] [Nonempty V] in
theorem node_odd (v : S.Nodes j) (p : L4 →+ ℤ) (hp : ∃ k, p z = 2*k+1) :
    ∃ k : ℤ, extend p (S.center z j v) = 2*(k:ℝ)+1 := by
  obtain ⟨k,hk⟩ := hp
  refine ⟨p v.val + p (S.step v.val j) - k - 1,?_⟩
  simp only [center,Y,doubled,map_add,map_sub,map_smul,smul_eq_mul,extend_at,hk]
  push_cast
  ring

namespace Band
variable {S} (H : S.Band z j)
include H

theorem charge_node (v : S.Nodes j) (p : L4 →+ ℤ)
    (hp : extend p (S.center z j v) = 1)
    (u : R4 →ₗ[ℝ] ℝ) (a b x y : ℝ)
    (hx : width (Y (V := V) z) (u + x • extend p + a • S.normal j) =
      (u + x • extend p + a • S.normal j) (S.center z j v))
    (hy : width (Y (V := V) z) (u + y • extend p + b • S.normal j) =
      (u + y • extend p + b • S.normal j) (S.center z j v)) :
    2*(y-x) ≤ (u + x • extend p) (S.center z j v) := by
  let U := u + x • extend p + a • S.normal j
  let W := u + y • extend p + b • S.normal j
  have hv := S.node_max v z U hx
  have hw := S.node_max v z W hy
  let X := coord embed S.step v.val U
  let Z := coord embed S.step v.val W
  let t := p (S.step v.val j)
  let A := S.speed v.val p
  let R := S.speed v.val (S.row j)
  let B := fun i => A i + t * R i
  have he : value (S.D z) X = (u + x • extend p) (S.center z j v) := by
    unfold X
    rw [← vertex_cost (S.chart z) v.val U]
    change U (Y z v.val) = _
    rw [← hv]; unfold U; rw [hx]
    simp [H.node_zero]
  rw [← he]
  have hX : ∀ i, 0 ≤ X i := coord_nonneg (S.chart z) hv
  have hZ : ∀ i, 0 ≤ Z i := coord_nonneg (S.chart z) hw
  have hR : ((∑ i, S.D z i * R i : ℤ):ℝ) = S.normal j (Y z v.val) :=
    S.price_speed _ _ _
  have hA : ((∑ i, S.D z i * A i : ℤ):ℝ) = extend p (Y z v.val) :=
    S.price_speed _ _ _
  have hd : ∀ i, S.D z i = 0 ∨ 2 ≤ S.D z i := fun i => Or.inr (H.deep i)
  have hvv (i) : Z i = X i + (y-x)*(A i:ℝ) + (b-a)*(R i:ℝ) := by
    simp only [Z,X,A,R,U,W,speed,coord,normal,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,extend_at,Int.cast_neg]
    ring
  rcases v.property with h|⟨h,_⟩
  · have h₀ : ∑ i, S.D z i * R i = 0 := by
      rw [H.level_eval,h] at hR
      norm_num at hR
      exact_mod_cast hR
    have h₁ : ∑ i, S.D z i * A i = 1 := by
      rw [S.middle v z h] at hp
      exact_mod_cast hA.trans hp
    exact lifted_pay hd hX hZ (fun i => by
      change |-S.row j (S.step v.val i)| ≤ 1
      rw [abs_neg]; exact H.step_bound _ h _) h₀ hvv h₁
  · have h₂ : ∑ i, S.D z i * R i = 2 := by
      rw [H.level_eval,h] at hR
      norm_num at hR
      exact_mod_cast hR
    have h₃ : ∑ i, S.D z i * B i = 1 := by
      have hb : (∑ i, S.D z i * B i) = (∑ i, S.D z i * A i) + t*(∑ i, S.D z i * R i) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by unfold B; ring)
      rw [hb,h₂]
      rw [center,map_add,map_smul,smul_eq_mul,extend_at] at hp
      exact_mod_cast (show ((∑ i, S.D z i * A i : ℤ):ℝ) + (t:ℝ)*2 = 1 by
        unfold t; linarith)
    have h₄ : b-a = (y-x)*(t:ℝ) := by
      have ex : U (Y z v.val) = U (S.center z j v) := hv.symm.trans hx
      have ey : W (Y z v.val) = W (S.center z j v) := hw.symm.trans hy
      have ev := S.at_step _ j ((S.level_zero j _).mp h)
      simp only [center,map_add,map_smul,smul_eq_mul] at ex ey
      simp only [U,W,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,extend_at,ev] at ex ey
      unfold t
      linarith
    rcases le_or_gt y x with hl|hl
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hl)).trans
        (Finset.sum_nonneg fun i _ => mul_nonneg
          (by exact_mod_cast (show 0 ≤ S.D z i by have := H.deep i; omega)) (hX i))
    refine pay2 hd (sub_nonneg.mpr hl.le) hX hZ (Or.inr ⟨B,?_,h₃⟩)
    intro i
    rw [hvv,h₄]
    unfold B
    push_cast
    ring

end Band
end Oda.Concrete.Smooth

