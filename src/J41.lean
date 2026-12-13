import J40

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j k : I} {v w : V} {x y d : L4} {t : ℤ}


omit [Fintype I] in
theorem sl_shift (S : Smooth V I) (i : I) (d x : L4) (t : ℤ) :
    S.sl i (x+t • d) = S.sl i x - t*S.row i d := by
  rw [S.sl_add,map_zsmul,zsmul_eq_mul,Int.cast_id]

omit [Fintype I] in
theorem segment (S : Smooth V I) (hx : Site V 1 x) (hy : Site V 1 y)
    (h : y=x+t • d) {s : ℤ} (hs : 0 ≤ s) (ht : s ≤ t) : Site V 1 (x+s • d) := by
  apply (S.sl_iff _).mpr;intro j
  have h₁ := (S.sl_iff _).mp hx j
  have h₂ := (S.sl_iff _).mp hy j
  rw [h,S.sl_shift] at h₂;rw [S.sl_shift]
  rcases le_total 0 (S.row j d) with ha|ha
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ht ha).trans (sub_nonneg.mp h₂))
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hs ha).trans h₁)

omit [Fintype I] in
theorem step_match (S : Smooth V I) (hi : S.level i v = 0)
    (h : ∀ j, S.level j v = 0 → j ≠ i → S.sl j y = S.sl j x) :
    y = x+(S.sl i y-S.sl i x) • S.step v i := by
  apply S.sl_ext v;intro j hj
  rw [S.sl_shift]
  by_cases he : j=i
  · subst j;rw [S.coeff_unit hi];ring
  rw [S.coeff_zero hj he,mul_zero,sub_zero];exact h j hj he

theorem climb_edge (S : Smooth V I) (hi : S.level i v = 0) :
    ∃ (w : V) (n : ℤ) (j : I), 1 ≤ n ∧ w.val = v.val+n • S.step v i ∧
      S.level j v = n ∧ S.level j w = 0 ∧ S.row j (S.step v i) = 1 := by
  have ha := (S.level_zero _ _).mp hi
  obtain ⟨w,n,hn,hw⟩ := S.edge_exists v i ha
  have he : ∃ j, S.row j w = S.height j ∧ S.row j v ≠ S.height j := by
    by_contra! h
    have he' := S.sl_ext w (x:=v.val) (y:=w.val) (fun j hj =>
      ((S.level_zero _ _).mpr (h _ ((S.level_zero _ _).mp hj))).trans hj.symm)
    have hx := congrArg (S.row i) he'
    rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,S.coeff_unit hi] at hx;omega
  obtain ⟨j,hj,hj'⟩ := he
  have h₁ := S.reverse_unit hw ha hj hj'
  have h₂ := S.on_vertex j v
  refine ⟨w,n,j,hn,hw,?_,(S.level_zero _ _).mpr hj,?_⟩ <;>
    rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at hj <;>
    rcases h₁ with h₁|h₁ <;> rw [h₁] at hj <;> unfold level at * <;> omega

end Oda.Concrete.Smooth

