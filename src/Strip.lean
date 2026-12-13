import Polytope

/-! Convert a symmetric body inside the doubled lens to lattice summands.
Even prescribed classes have an immediate decomposition. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {I W X M : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup M]

theorem inside_even {z : M} (e : M →+ X) (r : I → X →ₗ[ℝ] ℝ) (h : I → ℝ)
    (hd : ∀ i, 0 ≤ depth z e r h i) (hz : ∃ m : M, z = (2:ℤ) • m) :
    ∃ P Q, inside e r h P ∧ inside e r h Q ∧ P+Q = z := by
  obtain ⟨m,rfl⟩ := hz
  have hm : inside e r h m := by
    intro i
    have ht := hd i
    simp only [depth,two_zsmul,map_add] at ht
    linarith
  exact ⟨m,m,hm,hm,(two_zsmul _).symm⟩

theorem split_hull {z w : M} (e : M →+ X) (r : I → X →ₗ[ℝ] ℝ) (h : I → ℝ)
    (v : W → X) (hd : ∀ i, 0 ≤ depth z e r h i)
    (hstrip : ∀ i j, |r i (v j)| ≤ depth z e r h i)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {x : X} (hx : x ∈ convexHull ℝ (Set.range v))
    (he : e (z+(2:ℤ) • w) = t • x) :
    ∃ P Q, inside e r h P ∧ inside e r h Q ∧ P+Q = z := by
  apply pair_of_strip (w := w) hd
  intro i
  let d := depth z e r h i
  have hs : Set.range v ⊆ (r i) ⁻¹' Set.Icc (-d) d := by
    rintro _ ⟨j,rfl⟩
    exact abs_le.mp (hstrip i j)
  have hu := convexHull_min hs ((convex_Icc (-d) d).linear_preimage (r i)) hx
  have hy : |r i x| ≤ d := abs_le.mpr hu
  rw [he,map_smul,smul_eq_mul,sq_le_sq,abs_mul,abs_of_nonneg ht,abs_of_nonneg (hd i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hy

theorem uniform_profile {n : ℕ} {odd : (X →ₗ[ℝ] ℝ) → Prop}
    {h : (X →ₗ[ℝ] ℝ) → ℝ} {d : ℝ} (hd : 0 < d) (hu : ∀ f, odd f → d ≤ h f) :
    Profile odd h (fun _ : Fin n => 1/d) := by
  intro k
  have hset : {f | odd f ∧ 1/d < 1/h f} = (∅ : Set (X →ₗ[ℝ] ℝ)) :=
    Set.eq_empty_of_forall_notMem (fun f hf =>
      not_lt_of_ge (div_le_div_of_nonneg_left zero_le_one hd (hu f hf.1)) hf.2)
  rw [hset,Submodule.span_empty,finrank_bot]
  exact Nat.zero_le _

namespace Selling.Realization

variable [Fintype W] [Nonempty W] [FiniteDimensional ℝ X]
  {G : Metric M} {A : Realization G X} {z : M} {v : W → X}
  {cap : Fin 4 → ℝ}

/-- The test polytope need only be *contained* in the doubled lens. -/
theorem split_profile (B : K4 ≃+ M)
    (hsym : ∀ i, ∃ j, v j = -v i)
    (hfull : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (hc : ∀ k, 0 < cap k)
    (prof : Profile (A.oddOn z) (width v) cap)
    (ht : ∑ k, cap k ≤ 1)
    (r : I → X →ₗ[ℝ] ℝ) (h : I → ℝ) (hd : ∀ i, 0 ≤ depth z A.e r h i)
    (hstrip : ∀ i j, |r i (v j)| ≤ depth z A.e r h i) :
    ∃ P Q, inside A.e r h P ∧ inside A.e r h Q ∧ P+Q = z := by
  by_cases hz : ∃ m : M, z = (2:ℤ) • m
  · exact inside_even _ _ _ hd hz
  obtain ⟨w,x,hx,he⟩ := parity_polytope B hz hsym hfull hc prof
  exact split_hull _ r h v hd hstrip (Finset.sum_nonneg (fun i _ => (hc i).le)) ht hx he

theorem split_width_four (B : K4 ≃+ M)
    (hsym : ∀ i, ∃ j, v j = -v i)
    (hfull : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (hu : ∀ f, A.oddOn z f → 4 ≤ width v f)
    (r : I → X →ₗ[ℝ] ℝ) (h : I → ℝ) (hd : ∀ i, 0 ≤ depth z A.e r h i)
    (hstrip : ∀ i j, |r i (v j)| ≤ depth z A.e r h i) :
    ∃ P Q, inside A.e r h P ∧ inside A.e r h Q ∧ P+Q = z := by
  refine split_profile B hsym hfull (fun _ => by norm_num)
    (uniform_profile (by norm_num) hu) ?_ r h hd hstrip
  norm_num [Finset.sum_const]

end Selling.Realization
end Oda.Parity
