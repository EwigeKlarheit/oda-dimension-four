import Q7

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

/-- A vertex-only formulation: the real ray cone at each vertex is the
nonnegative span of a lattice basis. No facets or half-spaces are inputs. -/
theorem idp_of_unimodular_cones (hn : V.Nonempty)
    (hs : ∀ v : V, ∃ b : Module.Basis (Fin 4) ℤ L4,
      rayCone (hull V) (embed v.val) = orthant b) : IDP V := by
  choose b he using hs
  exact Atlas.idp ⟨hn, b, he⟩

/-- Four-dimensional integer decomposition in coordinates, with only
a nonempty finite set of integral vertices and smooth vertex cones. -/
theorem oda_four_vertices (hn : V.Nonempty)
    (hs : ∀ v : V, ∃ b : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ),
        {d : Fin 4 → ℝ | ∃ y ∈ convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))),
          ∃ t : ℝ, 0 ≤ t ∧ d = t • (y - embed4 v.val)} =
        {d : Fin 4 → ℝ | ∃ c : Fin 4 → ℝ, (∀ j, 0 ≤ c j) ∧
          d = ∑ j, c j • embed4 (b j)}) :
    ∀ k : ℕ, 0 < k → ∀ z : Fin 4 → ℤ,
        embed4 z ∈ (fun p : Fin 4 → ℝ => (k : ℝ) • p) ''
          convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) →
        ∃ l : List (Fin 4 → ℤ), l.length = k ∧ (∀ x ∈ l, embed4 x ∈
          convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ)))) ∧ l.sum = z := by
  simpa only [IDP, Site, hull, Nat.cast_one, one_smul, Set.image_id']
    using idp_of_unimodular_cones hn hs

end Oda.Concrete.Tangent

