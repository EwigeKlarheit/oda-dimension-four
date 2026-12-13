import Q8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}

variable {P : Set R4}

theorem finite_lattice (hP : IsCompact P) : (embed4 ⁻¹' P).Finite := by
  have bound (j : Fin 4) : ∃ n : ℕ, ∀ x ∈ P, |x j| ≤ (n : ℝ) := by
    obtain ⟨r, hr⟩ := hP.bddAbove_image (f := fun x => |x j|)
      (continuous_apply j).abs.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n, fun x hx => le_trans (hr ⟨x, hx, rfl⟩) hn.le⟩
  choose n hn using bound
  apply (Set.Finite.pi (fun j : Fin 4 => Set.finite_Icc (-(n j : ℤ)) (n j : ℤ))).subset
  intro x hx
  apply Set.mem_univ_pi.mpr
  intro j
  have h : - (n j : ℝ) ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ n j := abs_le.mp (hn j (embed4 x) hx)
  change - (n j : ℤ) ≤ x j ∧ x j ≤ (n j : ℤ)
  exact_mod_cast h

theorem extreme_vertices (hc : IsCompact P) (hv : Convex ℝ P) (hn : P.Nonempty)
    (hi : P.extremePoints ℝ ⊆ Set.range embed4) :
    ∃ V : Finset L4, V.Nonempty ∧ hull V = P ∧
      ∀ v : V, embed4 v.val ∈ P.extremePoints ℝ := by
  have hf : (embed4 ⁻¹' P.extremePoints ℝ).Finite :=
    (finite_lattice hc).subset (Set.preimage_mono (extremePoints_subset (𝕜 := ℝ) (A := P)))
  let V := hf.toFinset
  have he : embed4 '' (V : Set L4) = P.extremePoints ℝ := by
    rw [show (V : Set L4) = embed4 ⁻¹' P.extremePoints ℝ from hf.coe_toFinset]
    exact Set.image_preimage_eq_of_subset hi
  have h : hull V = P := by
    unfold hull
    rw [he]
    have hc' : (P.extremePoints ℝ).Finite := he ▸ V.finite_toSet.image embed4
    exact (hc'.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans
      (closure_convexHull_extremePoints hc hv)
  refine ⟨V, ?_, h, ?_⟩
  · obtain ⟨x, hx⟩ := hc.extremePoints_nonempty hn
    rw [← he] at hx
    obtain ⟨v, hv, _⟩ := hx
    exact ⟨v, hv⟩
  · intro v
    rw [← he]
    exact ⟨v.val, v.property, rfl⟩

end Oda.Concrete.Tangent

