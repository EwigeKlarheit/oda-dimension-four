import OdaXII

open OdaXII

/-- Independently type-check the theorem against explicit lattice/real hull
membership, eliminating the named Site, TwoNormal and IDP definitions. -/
theorem verify_explicit_idp :
  ∀ V : Finset (Fin 4 → ℤ),
    (∀ z : Fin 4 → ℤ, embed4 z ∈ (fun p : Fin 4 → ℝ => (2 : ℝ) • p) ''
      convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) →
      ∃ x y : Fin 4 → ℤ, embed4 x ∈ convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) ∧
        embed4 y ∈ convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) ∧ x + y = z)
      → ∀ k : ℕ, 0 < k → ∀ z : Fin 4 → ℤ,
        embed4 z ∈ (fun p : Fin 4 → ℝ => (k : ℝ) • p) ''
          convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) →
        ∃ l : List (Fin 4 → ℤ), l.length = k ∧ (∀ x ∈ l, embed4 x ∈
          convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ)))) ∧ l.sum = z := by
  simpa [TwoNormal, IDP, Site, hull] using OdaXII.idp_of_twoNormal

#check verify_explicit_idp
#print axioms verify_explicit_idp
#print axioms OdaXII.idp_of_twoNormal
