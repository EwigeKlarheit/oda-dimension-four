import Q10
noncomputable section
set_option autoImplicit false
namespace Oda.Sanity
open OdaXII Oda.Concrete Oda.Concrete.Tangent Set

/-- The exact compact-body theorem can be applied without an extra
hypothesis, here to the four-dimensional unit cube. -/
def cube : Set R4 := univ.pi fun _ => Icc (0 : ℝ) 1

theorem ends {x : R4} (hx : x ∈ cube.extremePoints ℝ) (i : Fin 4) :
    x i = 0 ∨ x i = 1 := by
  rw [cube, extremePoints_pi, mem_univ_pi] at hx
  obtain ⟨⟨h0, h1⟩, h⟩ := mem_extremePoints_iff_left.mp (hx i)
  by_cases hz : x i = 0
  · exact Or.inl hz
  by_cases ho : x i = 1
  · exact Or.inr ho
  have eq := h 0 (by simp) 1 (by simp)
    ⟨1 - x i, x i, sub_pos.mpr (lt_of_le_of_ne h1 ho), lt_of_le_of_ne h0 (Ne.symm hz), by ring, by simp⟩
  exact (hz eq.symm).elim

theorem cube_lattice : cube.extremePoints ℝ ⊆ Set.range embed4 := by
  intro x hx
  refine ⟨fun i => if x i = 0 then (0:ℤ) else 1, ?_⟩
  funext i
  rcases ends hx i with hi | hi <;> simp [embed4, hi]

def flip (x : R4) : L4 →ₗ[ℤ] L4 where
  toFun z := fun i => if x i = 0 then z i else -z i
  map_add' := by intro a b; funext i; by_cases h : x i = 0 <;> simp [h,add_comm]
  map_smul' := by intro a b; funext i; by_cases h : x i = 0 <;> simp [h]

def basis (x : R4) : Module.Basis (Fin 4) ℤ L4 :=
  (Pi.basisFun ℤ (Fin 4)).map (LinearEquiv.ofInvolutive (flip x) (by
    intro z
    funext i
    by_cases h : x i = 0 <;> simp [flip, h]))

theorem signed_sum (x c : R4) (i : Fin 4) :
    (∑ j, c j • embed (basis x j)) i = if x i = 0 then c i else -c i := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]
    change c i * ((flip x (Pi.single i 1) i : ℤ):ℝ) = _
    by_cases h : x i = 0 <;> simp [flip, h]
  · intro j _ hne
    rw [basis, Module.Basis.map_apply, Pi.basisFun_apply]
    change c j * ((flip x (Pi.single j 1) i : ℤ):ℝ) = _
    simp [flip, Ne.symm hne]
  · simp

theorem cube_smooth (x : R4) (hx : x ∈ cube.extremePoints ℝ) :
    rayCone cube x = orthant (basis x) := by
  ext d
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    rw [cube, mem_univ_pi] at hy
    refine ⟨fun j => if x j = 0 then t * y j else t * (1 - y j), ?_, ?_⟩
    · intro j
      by_cases h : x j = 0
      · simpa only [if_pos h] using mul_nonneg ht (hy j).1
      · simpa only [if_neg h] using mul_nonneg ht (sub_nonneg.mpr (hy j).2)
    · funext i
      rw [signed_sum, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rcases ends hx i with hi | hi
      · simp [hi]
      · simp [hi]; ring
  · rintro ⟨c, hc, rfl⟩
    let t := 1 + ∑ j, c j
    have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hc j)
    have hm (j) : c j / t ≤ 1 := by
      apply (div_le_iff₀ ht).mpr
      rw [one_mul]
      exact le_trans (Finset.single_le_sum (f := c) (fun k _ => hc k) (Finset.mem_univ j))
        (le_add_of_nonneg_left zero_le_one)
    let y : R4 := fun i => if x i = 0 then c i / t else 1 - c i / t
    have hy : y ∈ cube := by
      rw [cube, mem_univ_pi]
      intro i
      have h := div_nonneg (hc i) ht.le
      have hh := hm i
      by_cases hz : x i = 0
      · simpa [y, hz] using And.intro h hh
      · simp only [y, if_neg hz, mem_Icc]; constructor <;> linarith
    refine ⟨y, hy, t, ht.le, ?_⟩
    funext i
    rw [signed_sum, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases ends hx i with hi | hi
    · simp [y, hi, mul_div_cancel₀ _ ht.ne']
    · simp [y, hi, mul_div_cancel₀ _ ht.ne']

theorem unit_cube_idp :
    ∀ k : ℕ, 0 < k → ∀ z : Fin 4 → ℤ,
      (fun j => (z j : ℝ)) ∈ (fun p : Fin 4 → ℝ => (k : ℝ) • p) '' cube →
      ∃ l : List (Fin 4 → ℤ), l.length = k ∧
        (∀ x ∈ l, (fun j => (x j : ℝ)) ∈ cube) ∧ l.sum = z :=
  oda_four cube (isCompact_univ_pi (fun _ => isCompact_Icc))
    (convex_pi (fun _ _ => convex_Icc _ _))
    ⟨0, mem_univ_pi.mpr (fun _ => ⟨le_rfl, zero_le_one⟩)⟩
    cube_lattice (fun x hx => ⟨basis x, cube_smooth x hx⟩)

end Oda.Sanity

#print axioms Oda.Sanity.unit_cube_idp
