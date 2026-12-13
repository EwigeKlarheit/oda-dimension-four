import Pivot

/-! If the objective drops along the exposed middle section and no
horizontal step drops it, a descending/rising pair already witnesses
the drop. No classification of the individual singular vertices is needed. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I : Type*} [Fintype I]
theorem choose_pair {r a : I → ℤ} {w : I → ℝ}
    (hr : ∀ i, -1 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hz : ∑ i, (r i:ℝ)*w i = 0) (ha : 0 < ∑ i, (a i:ℝ)*w i)
    (hh : ∀ i, 0 < w i → r i = 0 → a i ≤ 0) :
    ∃ i l, 0 < w i ∧ 0 < w l ∧ r i = -1 ∧ 0 < r l ∧ 1 ≤ a l + r l*a i := by
  classical
  let F := Finset.univ.filter (fun i => 0 < w i ∧ r i = -1)
  have hn : F.Nonempty := by
    by_contra h
    have h₀ (i) (hi : 0 < w i) : 0 ≤ r i := by
      by_contra! h'
      exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,by have := hr i; omega⟩⟩
    have h₁ (i) : 0 ≤ (r i:ℝ)*w i := by
      rcases (hw i).eq_or_lt with h'|h'
      · rw [← h',mul_zero]
      exact mul_nonneg (by exact_mod_cast h₀ i h') h'.le
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h₁ i)).mp hz
    apply ha.not_ge
    apply Finset.sum_nonpos
    intro i _
    rcases (hw i).eq_or_lt with h'|h'
    · rw [← h',mul_zero]
    have h₃ : (r i:ℝ) = 0 := (mul_eq_zero.mp (h₂ i (Finset.mem_univ i))).resolve_right h'.ne'
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh i h' (by exact_mod_cast h₃)) h'.le
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image F a hn
  obtain ⟨hi₀,hi₁⟩ := (Finset.mem_filter.mp hi).2
  by_contra! h
  have hl (l) (hw' : 0 < w l) : a l + r l * a i ≤ 0 := by
    rcases lt_trichotomy (r l) 0 with h'|h'|h'
    · have he : r l = -1 := by have := hr l; omega
      have hm := hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw',he⟩)
      rw [he,neg_one_mul]; omega
    · simpa [h'] using hh l hw' h'
    have := h i l hi₀ hw' hi₁ h'; omega
  have hn' : (∑ l, (a l:ℝ)*w l) + (a i:ℝ) * (∑ l, (r l:ℝ)*w l) ≤ 0 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro l _
    rcases (hw l).eq_or_lt with h'|h'
    · simp [← h']
    have he : (a l:ℝ) + (r l:ℝ)*(a i:ℝ) ≤ 0 := by exact_mod_cast hl l h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg he h'.le]
  linarith [show (a i:ℝ) * (∑ l, (r l:ℝ)*w l) = 0 by rw [hz,mul_zero]]
end Oda.Parity.Wall
