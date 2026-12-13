import Q9

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}

/-- Smooth four-dimensional lattice polytopes have the integer decomposition
property. The only geometric hypotheses are compact convexity, integral
vertices and unimodular tangent cones at those vertices. -/
theorem oda_four (P : Set (Fin 4 → ℝ))
    (compact : IsCompact P) (convex : Convex ℝ P) (nonempty : P.Nonempty)
    (integral : P.extremePoints ℝ ⊆ Set.range (fun z : Fin 4 → ℤ => fun j => (z j : ℝ)))
    (smooth : ∀ x ∈ P.extremePoints ℝ,
      ∃ b : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ),
        {d : Fin 4 → ℝ | ∃ y ∈ P, ∃ t : ℝ, 0 ≤ t ∧ d = t • (y - x)} =
        {d : Fin 4 → ℝ | ∃ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) ∧
          d = ∑ j, c j • (fun i => (b j i : ℝ))}) :
    ∀ k : ℕ, 0 < k → ∀ z : Fin 4 → ℤ,
      (fun j => (z j : ℝ)) ∈ (fun p : Fin 4 → ℝ => (k : ℝ) • p) '' P →
      ∃ l : List (Fin 4 → ℤ), l.length = k ∧
        (∀ x ∈ l, (fun j => (x j : ℝ)) ∈ P) ∧ l.sum = z := by
  obtain ⟨V, hn, he, hv⟩ := extreme_vertices compact convex nonempty integral
  have hS : ∀ v : V, ∃ b : Module.Basis (Fin 4) ℤ L4,
      rayCone (hull V) (embed v.val) = orthant b := by
    intro v
    rw [he]
    exact smooth _ (hv v)
  rw [← he]
  exact oda_four_vertices hn hS

end Oda.Concrete.Tangent

