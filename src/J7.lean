import J6

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Tariff
variable {d : I → ℤ} {i : I} (hd : ∀ i, 3 ≤ d i)

omit [Fintype I] in
theorem low (hi : 0 < a i) (h : 3 ≤ d i) : d i ≤ d i * a i :=
  le_mul_of_one_le_right (by omega) (by omega)

include hd
theorem pos_cases : (∀ i, a i ≤ 0) ∧ pos d a = 0 ∨ ∃ i, 0 < a i ∧ d i ≤ pos d a := by
  by_cases h : ∀ i, a i ≤ 0
  · exact .inl ⟨h,by simp [pos,h]⟩
  push Not at h
  obtain ⟨j,hj⟩ := h;exact .inr ⟨j,hj,(low hj (hd j)).trans (single hd hj)⟩

theorem neg_cases : (∀ i, 0 ≤ a i) ∧ neg d a = 0 ∨ ∃ i, a i < 0 ∧ d i ≤ neg d a := by
  simpa only [neg,neg_pos,neg_nonpos] using pos_cases (a:=fun i => -a i) hd

theorem small (hi : 0 < a i) (hp : pos d a ≤ 5) :
    a i = 1 ∧ pos d a = d i ∧ ∀ j, j ≠ i → a j ≤ 0 := by
  classical
  have hr : ∀ j, j ≠ i → a j ≤ 0 := by
    intro j hn
    by_contra! hj
    have := dual hd hj hi hn
    have ha := low hj (hd j);have hb := low hi (hd i)
    have := hd i;have := hd j;omega
  have ha : a i = 1 := by
    by_contra! hn
    have := single hd hi
    have h₁ : 3*2 ≤ d i*a i := mul_le_mul (hd i) (by omega) (by omega) (by have := hd i;omega)
    omega
  refine ⟨ha,?_,hr⟩
  unfold pos;rw [Finset.sum_eq_single i]
  · simp [ha]
  · intro j _ hj;rw [max_eq_right (hr j hj),mul_zero]
  simp

theorem small_neg (hi : a i < 0) (hp : neg d a ≤ 5) :
    a i = -1 ∧ neg d a = d i ∧ ∀ j, j ≠ i → 0 ≤ a j := by
  have he := small (a:=fun j => -a j) hd (neg_pos.mpr hi) hp
  have : -a i = 1 := he.1
  exact ⟨by omega,he.2.1,fun j hj => neg_nonpos.mp (he.2.2 _ hj)⟩

end Tariff

end Oda.Concrete.Smooth

