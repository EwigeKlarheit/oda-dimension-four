import TriSharp

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity
namespace Selling.Realization
variable {W X M I : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  [Fintype W] [Nonempty W] [FiniteDimensional ℝ X]
  {G : Metric M} {A : Realization G X} {z : M} {v : W → X}
  {a b c : M} {cap : Fin 3 → ℝ}

/-- Sharp parity covering in rank three. J is given by a finite symmetric
spanning family v. width v is its actual support function. The only
threshold premise is the rank of the strict reciprocal superlevels. -/
theorem parity_polytope_three (B : Basis3 a b c) (hz : ¬∃ m : M, z = (2:ℤ) • m)
    (hsym : ∀ i, ∃ j, v j = -v i)
    (hfull : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (hc : ∀ k, 0 < cap k)
    (prof : Profile (A.oddOn z) (width v) cap) :
    ∃ w : M, ∃ x ∈ convexHull ℝ (Set.range v),
      A.e (z+(2:ℤ) • w) = (∑ k, cap k) • x := by
  let b := ∑ k, cap k
  have hb : 0 < b := Finset.sum_pos (fun k _ => hc k) Finset.univ_nonempty
  have h₀ : ∀ k, 0 ≤ cap k := fun k => (hc k).le
  have hp : ∀ f, A.oddOn z f → 0 < width v f :=
    fun f hf => width_positive hsym hfull f (odd_ne f hf)
  obtain ⟨L,hL⟩ := simultaneous v (A.rank_three B) h₀ hb hp
    (fun f _ => width_at v f) prof
  let D : DualMetric X := {
    j := L.moment v b
    symm := fun f g => L.moment_symm v b g f
    positive := nonsingular L (Coordinates.three B) hb hz hfull (fun f _ => width_le v f) hL
  }
  have hl (f) (hf : A.oddOn z f) : width v f ≤ f (D.j f) := by
    change width v f ≤ f (L.moment v b f)
    rw [L.moment_sq]
    exact hL f hf
  obtain ⟨w,hw⟩ := sharp_three (A := D.realize A (Coordinates.three B)) B hp
    (fun f hf _ hu => D.inv_lower f (hp f hf) (hl f hf) hu) prof h₀
  let y := A.e (z+(2:ℤ) • w)
  have hq : D.inv y (D.j (D.inv y)) ≤ b := by rw [D.right]; exact hw
  obtain ⟨x,hx,he⟩ := L.in_hull hsym (D.inv y) hb hq
  exact ⟨w,x,hx,(D.right y).symm.trans he⟩

/-- The test polytope need only be *contained* in the doubled lens. -/
theorem split_profile_three (B : Basis3 a b c)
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
  obtain ⟨w,x,hx,he⟩ := parity_polytope_three B hz hsym hfull hc prof
  exact split_hull _ r h v hd hstrip (Finset.sum_nonneg (fun i _ => (hc i).le)) ht hx he

theorem split_width_three (B : Basis3 a b c)
    (hsym : ∀ i, ∃ j, v j = -v i)
    (hfull : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (hu : ∀ f, A.oddOn z f → 3 ≤ width v f)
    (r : I → X →ₗ[ℝ] ℝ) (h : I → ℝ) (hd : ∀ i, 0 ≤ depth z A.e r h i)
    (hstrip : ∀ i j, |r i (v j)| ≤ depth z A.e r h i) :
    ∃ P Q, inside A.e r h P ∧ inside A.e r h Q ∧ P+Q = z := by
  refine split_profile_three B hsym hfull (fun _ => by norm_num)
    (uniform_profile (by norm_num) hu) ?_ r h hd hstrip
  norm_num [Finset.sum_const]

end Selling.Realization
end Oda.Parity
