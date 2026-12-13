import Selection

/-! Deep lattice targets split in dimension four. There is no auxiliary
width estimate, minimizer, polytope inside the lens, or missing fan-wall
lemma as a hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
open Selling
variable {I V X M : Type*} [Fintype I] [Fintype V] [Nonempty V]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup M] [FiniteDimensional ℝ X]
  {G : Selling.Metric M} {A : Realization G X}
  {z : M} {P : V → M} {s : V → I → M} {d : I → ℤ}
  {r : I → X →ₗ[ℝ] ℝ} {h : I → ℝ}

theorem split_deep (B : K4 ≃+ M) (C : Chart A.e z P s r d)
    (he : ∀ i, (d i:ℝ) = depth z A.e r h i) (hd : ∀ i, 4 ≤ d i) :
    ∃ p q, inside A.e r h p ∧ inside A.e r h q ∧ p+q = z := by
  have hr (i) : 1 ≤ depth z A.e r h i := by
    rw [← he]
    exact_mod_cast (show 1 ≤ d i by have := hd i; omega)
  have hu (f) (hf : A.oddOn z f) : ∃ x, (∀ i, |r i x| ≤ depth z A.e r h i) ∧ 4 ≤ f x :=
    lens (fun u => endpoint C hd u hf) r _ (fun v i => (C.feasible v i).trans (he i).le)
  obtain ⟨_,_,_,_,hs,hf,hw,hi⟩ := finite_selection (Coordinates.four B) (r := r)
    (c := fun _ => 4) (C := 4) hr (fun _ _ => le_rfl) hu
  exact Realization.split_width_four B hs hf hw r h (fun i => zero_le_one.trans (hr i)) hi

end Oda.Parity.Wall

