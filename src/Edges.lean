import Integrated

/-! Obtain another true integral vertex along every active step,
rather than assuming auxiliary edge lengths as part of smoothness. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

omit [Fintype I] in
theorem on_vertex (i : I) (v : V) : S.row i v ≤ S.height i := by
  have hh : extend (S.row i) (embed v) ≤ S.height i := (S.exact_hull _).mp (vertex v) i
  rw [extend_at] at hh
  exact_mod_cast hh

theorem edge_exists (v : V) (j : I) (hj : S.row j v = S.height j) :
    ∃ (w : V) (k : ℤ), 1 ≤ k ∧ w.val = v.val + k • S.step v j := by
  classical
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  let T := Finset.univ.filter (fun i => S.row i v = S.height i ∧ i ≠ j)
  let u := ∑ i ∈ T, S.normal i
  let Y := doubled embed 0 (fun v : V => v.val)
  have hc (i) (w : V) : S.normal i (Y w) = 2 * (S.row i w:ℝ) := by
    simp [Y,normal,doubled,extend_at,two_mul]
  have hle (w : V) (i) (hi : i ∈ T) : S.normal i (Y w) ≤ S.normal i (Y v) := by
    rw [hc,hc,(Finset.mem_filter.mp hi).2.1]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast S.on_vertex i w) (by norm_num)
  have h₀ (w : V) : 0 ≤ u (Y v) - u (Y w) := by
    unfold u
    rw [LinearMap.sum_apply,LinearMap.sum_apply,sub_nonneg]
    exact Finset.sum_le_sum (hle w)
  have hp : ∃ w : V, u (Y v) - u (Y w) = 0 ∧ S.normal j (Y w) < S.normal j (Y v) := by
    by_contra! hn
    obtain ⟨ε,hε,hu⟩ := advance _ (fun w => S.normal j (Y v) - S.normal j (Y w)) h₀
      (fun w h => sub_nonpos.mpr (hn w h))
    let q := u - ε • S.normal j
    have hv : width Y q = q (Y v) := by
      apply le_antisymm _ (width_le _ _ _)
      obtain ⟨w,hw⟩ := width_at Y q
      rw [← hw]
      simp only [q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      linarith [hu w]
    have ha := coord_nonneg (S.chart 0) hv j
    have he : u (embed (S.step v j)) = 0 := by
      unfold u; rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero (fun i h => S.off_step v i j
        (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2)
    change 0 ≤ -(u (embed (S.step v j)) - ε * S.normal j (embed (S.step v j))) at ha
    rw [he,S.at_step v j hj] at ha
    linarith
  obtain ⟨w,hw,hl⟩ := hp
  rw [hc,hc] at hl
  let k := S.row j v - S.row j w
  refine ⟨w,k,?_,?_⟩
  · have lt : S.row j w < S.row j v := by
      exact_mod_cast (show (S.row j w:ℝ) < S.row j v by linarith)
    unfold k; omega
  · apply Oda.Assembly.embed_inj
    apply sub_eq_zero.mp
    apply S.separates v
    intro i hi
    change S.normal i (embed w - embed (v.val + k • S.step v j)) = 0
    rw [map_sub,map_add,map_add,map_zsmul,map_zsmul]
    by_cases he : i = j
    · subst i
      rw [S.at_step v j hj,normal,extend_at,extend_at,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
      unfold k
      push_cast
      ring
    · rw [S.off_step v i j hi he,smul_zero,add_zero,normal,extend_at,extend_at]
      unfold u at hw
      rw [LinearMap.sum_apply,LinearMap.sum_apply,← Finset.sum_sub_distrib] at hw
      have ht : S.normal i (Y v) - S.normal i (Y w) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun l h => sub_nonneg.mpr (hle w l h))).mp hw i (by simp [T,hi,he])
      rw [hc,hc] at ht
      linarith
end Oda.Concrete.Smooth

