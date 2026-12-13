import J24

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable (S)
omit [Fintype I] in
theorem coeff_unit {v : V} {j : I} (hj : S.level j v = 0) : S.row j (S.step v j) = -1 := by
  have h := (S.level_zero _ _).mp hj
  rw [step,if_pos h,S.dual v j h]

omit [Fintype I] in
theorem coeff_zero {v : V} {j k : I} (hj : S.level j v = 0) (hne : j ≠ k) :
    S.row j (S.step v k) = 0 := by
  have h := (S.level_zero _ _).mp hj
  unfold step;split
  · rename_i ht;exact S.off _ _ _ h ht hne
  exact map_zero _

theorem unit_site (v : V) (i : I) : Site V 1 (v.val + S.step v i) := by
  apply (S.sl_iff _).mpr
  intro j
  rw [S.sl_add]
  by_cases hi : S.row i v = S.height i
  · obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i hi
    have hs := S.level_nonneg j w
    rw [level,hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at hs
    unfold sl
    have := S.on_vertex j v
    by_contra! h
    have := le_mul_of_one_le_left (show 0 ≤ S.row j (S.step v i) by omega) hk
    omega
  rw [step,if_neg hi,map_zero,sub_zero]
  exact S.level_nonneg j v

def chartPoint (v : V) (f : I → ℤ) := v.val + ∑ j, f j • S.step v j

theorem chartPoint_sl (v : V) (f : I → ℤ) (j : I) (hj : S.level j v = 0) :
    S.sl j (S.chartPoint v f) = f j := by
  classical
  rw [chartPoint,S.sl_add,show S.sl j v = 0 from hj,map_sum,Finset.sum_eq_single j]
  · rw [map_zsmul,S.coeff_unit hj,zsmul_eq_mul,Int.cast_id];ring
  · intro k _ hk;rw [map_zsmul,S.coeff_zero hj hk.symm,smul_zero]
  simp

omit [Fintype I] in
theorem sl_ext (v : V) {x y : L4} (he : ∀ j, S.level j v = 0 → S.sl j x = S.sl j y) :
    x = y := by
  apply embed_inj
  change embed x = embed y
  apply sub_eq_zero.mp
  apply S.separates v
  intro j hj
  have := he j ((S.level_zero _ _).mpr hj)
  unfold sl at this
  rw [map_sub,extend_at,extend_at,sub_eq_zero]
  exact_mod_cast (show S.row j x = S.row j y by omega)

end Oda.Concrete.Smooth

