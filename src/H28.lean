import H27
import Five

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

variable (S) in
def bank (i : I) : Row := ⟨-S.row i,S.height i⟩

variable (S) in
theorem bank_real (i : I) (p : R4) : (bank S i).r p = (S.height i:ℝ) - S.normal i p := by
  simp [bank,Row.r,normal,sub_eq_add_neg]

variable (S) in
theorem bank_int (i : I) (x : L4) : (bank S i).s x = S.height i - S.row i x := by
  simp [bank,Row.s,sub_eq_add_neg]

variable (S) in
theorem bank_form (i : I) : extend (bank S i).n = -S.normal i := by simp [bank,normal]

variable (S) in
theorem bank_hull {p : R4} :
    (∀ i, 0 ≤ (bank S i).r p) ↔ p ∈ hull V := by
  simp only [S.exact_hull,bank_real,normal,sub_nonneg]

variable (S) in
theorem common [Fintype I] {p : R4} (hp : p ∈ hull V) :
    ∃ v : V, ∀ i, (bank S i).r p = 0 → S.row i v = S.height i := by
  classical
  let A := Finset.univ.filter (fun i => (bank S i).r p = 0)
  let F := ∑ i ∈ A, S.normal i
  by_contra! h
  have hlt : hull V ⊆ {q | F q < F p} := by
    refine convexHull_min ?_ (convex_halfSpace_lt F.isLinear _)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,hk,hk'⟩ := h ⟨x,hx⟩
    change F (embed x) < F p
    simp only [F,LinearMap.sum_apply]
    have hh (i) (hi : i ∈ A) : S.normal i p = (S.height i:ℝ) := by
      have := (Finset.mem_filter.mp hi).2
      rw [bank_real] at this
      exact (sub_eq_zero.mp this).symm
    have hk'' : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
    refine Finset.sum_lt_sum (fun i hi => (show S.normal i (embed x) ≤ (S.height i:ℝ) from
      (S.exact_hull _).mp (vertex ⟨x,hx⟩) i).trans_eq (hh i hi).symm) ⟨k,hk'',?_⟩
    rw [hh k hk'',normal,extend_at]
    exact_mod_cast (S.on_vertex k ⟨x,hx⟩).lt_of_ne hk'
  exact (lt_irrefl (F p)) (hlt hp)

end Oda.Concrete.Smooth.Walls

