import H33

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

namespace Track
variable {W U} {x : L4} {σ : ℤ} (A : W.Track U x σ)

def atT (t : ℝ) := embed x + t • embed A.m
theorem real_at (k : I) (t : ℝ) :
    (bank S k).r (A.atT t) = ((bank S k).s x:ℝ)+t*((bank S k).n A.m:ℝ) := by
  rw [atT,Row.along,Row.at_int,extend_at]

theorem rows (t : ℝ) : (bank S A.i).r (A.atT t) = 0 ∧ (bank S A.j).r (A.atT t) = 0 := by
  simp [A.real_at,A.hi,A.hj,A.i0,A.j0]

variable [Fintype I]
theorem rate (he : σ = 1 ∨ σ = -1) {t : ℝ} (hp : A.atT t ∈ hull V)
    {k : I} (hk : (bank S k).r (A.atT t) = 0) :
    -2 ≤ (bank S k).n A.m ∧ (bank S k).n A.m ≤ 2 := by
  obtain ⟨v,hv⟩ := common S hp
  let R : S.Ridge := ⟨v,A.i,A.j,hv _ (A.rows t).1,hv _ (A.rows t).2⟩
  have h₁ : S.row R.a A.m = 0 := neg_eq_zero.mp A.i0
  have h₂ : S.row R.b A.m = 0 := neg_eq_zero.mp A.j0
  have ht := W.rise_bound U (R:=R) A.independent k (hv _ hk)
  change -2 ≤ -S.row k A.m ∧ -S.row k A.m ≤ 2
  rcases he with h|h
  · have := ht A.m h₁ h₂ (A.wi.trans h) (A.uj.trans h);omega
  have hr := ht (-A.m) (by rw [map_neg,h₁,neg_zero]) (by rw [map_neg,h₂,neg_zero])
    (by rw [map_neg,A.wi,h,neg_neg]) (by rw [map_neg,A.uj,h,neg_neg])
  rw [map_neg] at hr;exact hr

theorem start (he : σ = 1 ∨ σ = -1) (hp : A.atT (1/2) ∈ hull V)
    {k : I} (hk : (bank S k).r (A.atT (1/2)) = 0) : (bank S k).s x ≤ 1 := by
  have h : (-2:ℝ) ≤ (bank S k).n A.m := by exact_mod_cast (A.rate he hp hk).1
  rw [real_at] at hk
  exact_mod_cast (show ((bank S k).s x:ℝ) ≤ 1 by linarith)

theorem reach (he : σ = 1 ∨ σ = -1) (hx : embed x ∈ hull V)
    (hf : ∀ k, (bank S k).s x = 0 → 0 ≤ (bank S k).n A.m) :
    A.atT (1/2) ∈ hull V := by
  classical
  let C := Finset.univ.filter (fun k => (bank S k).n A.m < 0)
  let t := fun k => ((bank S k).s x:ℝ) / -((bank S k).n A.m:ℝ)
  have pos (k) (hk : k ∈ C) : 0 < -((bank S k).n A.m:ℝ) := by
    exact neg_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hk).2)
  have nul (k) : (0:ℝ) ≤ (bank S k).s x := by
    rw [← Row.at_int];exact (bank_hull S).mpr hx k
  have go (r : ℝ) (hr : 0 ≤ r) (hm : ∀ k ∈ C, r ≤ t k) : A.atT r ∈ hull V := by
    rw [← bank_hull S]
    intro k
    rw [real_at]
    by_cases hk : (bank S k).n A.m < 0
    · have h : k ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      have := (le_div_iff₀ (pos _ h)).mp (hm _ h)
      linarith
    exact add_nonneg (nul _) (mul_nonneg hr (by exact_mod_cast le_of_not_gt hk))
  refine go _ (by norm_num) ?_
  intro k hk
  obtain ⟨i,hi,ht⟩ := Finset.exists_min_image C t ⟨k,hk⟩
  have hti := div_nonneg (nul i) (pos _ hi).le
  have hm := go (t i) hti ht
  have hi' : (bank S i).r (A.atT (t i)) = 0 := by
    rw [real_at]
    have h : t i * -((bank S i).n A.m:ℝ) = (bank S i).s x := div_mul_cancel₀ _ (pos _ hi).ne'
    linarith
  have hn : (1:ℝ) ≤ (bank S i).s x := by
    have hh : 0 ≤ (bank S i).s x := by exact_mod_cast nul i
    have h' : (bank S i).s x ≠ 0 := fun h => ((Finset.mem_filter.mp hi).2).not_ge (hf i h)
    exact_mod_cast (show 1 ≤ (bank S i).s x by omega)
  have h : (-2:ℝ) ≤ (bank S i).n A.m := by exact_mod_cast (A.rate he hm hi').1
  exact (le_div_iff₀ (pos _ hi) |>.mpr (by linarith : (1/2:ℝ) * -((bank S i).n A.m:ℝ) ≤
    (bank S i).s x)).trans (ht k hk)
end Track

end Oda.Concrete.Smooth.Walls

