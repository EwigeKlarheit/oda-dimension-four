import Defect

/-! The two neighbouring actual edges pay the opposite support run.
In the plane of the two selected steps the virtual section point is a
strict weighted average of a unit point on each edge. This argument
replaces a classification of all two-face polygons. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  (S : Smooth V I) {j i l : I} {z : L4} {U : R4 →ₗ[ℝ] ℝ}
  {E : ℝ} {v t w s : V} {k m : ℤ}

theorem one_edge {r : L4} (hk : 1 ≤ k) (he : w.val = v.val + k • r)
    (ht : width (Y (V := V) z) U = E) :
    U (Y z v) + 2*U (embed r) ≤ E ∧
    (E ≤ U (Y z v) + 2*U (embed r) → U (Y z w) = E) := by
  have h₀ := (width_le (Y z) U v).trans ht.le
  have h₁ := (width_le (Y z) U w).trans ht.le
  rw [advance_Y he] at h₁ ⊢
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · by_contra! h
    nlinarith
  · intro h
    nlinarith

theorem bridge (he : t.val = v.val + S.step v i)
    (hl : 0 < S.speed v (S.row j) l)
    (hp : embed (S.step t l) =
      embed (S.step v l) + (S.speed v (S.row j) l:ℝ) • embed (S.step v i))
    (hm : 1 ≤ m) (hs : s.val = v.val + m • S.step v l)
    (hk : 1 ≤ k) (hw : w.val = t.val + k • S.step t l)
    (ht : width (Y (V := V) z) U = E)
    (hc : E ≤ U (Y z v) + 2*U (embed (S.step t l))) :
    S.Quote z w U E ∧ U (Y z s) = E := by
  have h₀ := one_edge hm hs ht
  have h₁ := one_edge hk hw ht
  let r := (S.speed v (S.row j) l:ℝ)
  have hr : 0 < r := by unfold r; exact_mod_cast hl
  have ht' : U (Y z t) = U (Y z v) + 2*U (embed (S.step v i)) := by
    have he' : t.val = v.val + (1:ℤ) • S.step v i := by simpa using he
    simpa using advance_Y he' z U
  have hb : (1+r)*(U (Y z v) + 2*U (embed (S.step t l))) =
      U (Y z v) + 2*U (embed (S.step v l)) + r*(U (Y z t) + 2*U (embed (S.step t l))) := by
    rw [ht',hp,map_add,map_smul,smul_eq_mul]
    unfold r
    ring
  have h₂ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+r by linarith)
  rw [hb] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁.1 hr.le
  refine ⟨⟨ht,h₁.2 ?_,(S.chart z).feasible _⟩,h₀.2 ?_⟩
  · by_contra! h
    linarith [mul_lt_mul_of_pos_left h hr,h₀.1]
  · linarith

omit [Fintype I] [Nonempty V] in
theorem base_edge (ht : S.level j t = 0)
    (hl : S.row l t = S.height l) (hne : l ≠ j)
    (hw : w.val = t.val + k • S.step t l) : S.level j w = 0 := by
  have h₀ := (S.level_zero _ _).mp ht
  have h₁ := S.off t j l h₀ hl hne.symm
  rw [level,hw,map_add,map_zsmul,step,if_pos hl,h₁,smul_zero,add_zero]
  exact ht

omit [Fintype I] [Nonempty V] in
theorem above_edge (hv : S.level j v = 1)
    (hl : 0 < S.speed v (S.row j) l) (hm : 1 ≤ m)
    (hs : s.val = v.val + m • S.step v l) : S.row j s ≠ S.height j := by
  rw [hs,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  unfold level at hv
  unfold speed at hl
  nlinarith

end Oda.Concrete.Smooth
