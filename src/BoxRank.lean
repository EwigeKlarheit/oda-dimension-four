import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Set

namespace OdaXII
set_option autoImplicit false

/-- A finite collection of strictly positive real values has a common
positive lower bound, including when the collection is empty. -/
private theorem finite_room {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s has ih =>
    obtain ⟨ε, hp, hε⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha := hf a (Finset.mem_insert_self a s)
    refine ⟨min ε (f a), lt_min hp ha, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact min_le_right .. 
    · exact (min_le_left ..).trans (hε i h)

/-- Select a point in a nonempty box fiber whose **fractional occurrences**
have linearly independent columns. The index type represents occurrences,
not values, and no injectivity assumption is made on the columns. -/
theorem fractional_columns_independent {I : Type*} [Fintype I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : I → E) (x : E)
    (feasible : ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      ∑ i, t i • a i = x) :
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      (∑ i, t i • a i = x) ∧
      LinearIndepOn ℝ a {i | 0 < t i ∧ t i < 1} := by
  classical
  let A : (I → ℝ) → E := fun t => ∑ i, t i • a i
  let B : Set (I → ℝ) := Set.Icc 0 1 ∩ A ⁻¹' {x}
  have hA : Continuous A := by
    unfold A
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have hB : IsCompact B := isCompact_Icc.inter_right (isClosed_singleton.preimage hA)
  have hNE : B.Nonempty := by
    rcases feasible with ⟨t, ht, hx⟩
    exact ⟨t, ⟨fun i => (ht i).1, fun i => (ht i).2⟩, hx⟩
  obtain ⟨t, ht⟩ := hB.extremePoints_nonempty hNE
  have hbox : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := fun i => ⟨ht.1.1.1 i, ht.1.1.2 i⟩
  refine ⟨t, hbox, ht.1.2, linearIndepOn_iff''.mpr ?_⟩
  intro s g hs hgz hsum i hi
  by_contra hgi
  let room : I → ℝ := fun j => min (t j) (1 - t j) / (|g j| + 1)
  obtain ⟨ε, hε, hlo⟩ := finite_room s room (by
    intro j hj
    have hj' : 0 < t j ∧ t j < 1 := hs hj
    exact div_pos (lt_min hj'.1 (sub_pos.mpr hj'.2))
      (by linarith [abs_nonneg (g j)]))
  let u : I → ℝ := fun j => t j + ε * g j
  let v : I → ℝ := fun j => t j - ε * g j
  have hsteps (j : I) : |ε * g j| ≤ min (t j) (1 - t j) := by
    by_cases hj : j ∈ s
    · have hden : 0 < |g j| + 1 := by linarith [abs_nonneg (g j)]
      have h1 := (le_div_iff₀ hden).mp (hlo j hj)
      rw [abs_mul, abs_of_pos hε]
      linarith
    · simpa [hgz j hj] using le_min (hbox j).1 (sub_nonneg.mpr (hbox j).2)
  have hdelta : A g = 0 := by
    unfold A
    rw [← hsum]
    exact (Finset.sum_subset (Finset.subset_univ s)
      (fun j _ hj => by simp [hgz j hj])).symm
  have hu : u ∈ B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      have h := (abs_le.mp ((hsteps j).trans (min_le_left ..))).1
      change 0 ≤ t j + ε * g j
      linarith
    · intro j
      have h := (abs_le.mp ((hsteps j).trans (min_le_right ..))).2
      change t j + ε * g j ≤ 1
      linarith
    · change (∑ j, (t j + ε * g j) • a j) = x
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      change A t + ε • A g = x
      rw [hdelta, smul_zero, add_zero]
      exact ht.1.2
  have hv : v ∈ B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      have h := (abs_le.mp ((hsteps j).trans (min_le_left ..))).2
      change 0 ≤ t j - ε * g j
      linarith
    · intro j
      have h := (abs_le.mp ((hsteps j).trans (min_le_right ..))).1
      change t j - ε * g j ≤ 1
      linarith
    · change (∑ j, (t j - ε * g j) • a j) = x
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      change A t - ε • A g = x
      rw [hdelta, smul_zero, sub_zero]
      exact ht.1.2
  have hm : t ∈ openSegment ℝ u v := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    change (1/2:ℝ) * (t j + ε * g j) + (1/2:ℝ) * (t j - ε * g j) = t j
    ring
  have he := congrFun (ht.2 hu hv hm) i
  change t i + ε * g i = t i at he
  exact (mul_ne_zero (ne_of_gt hε) hgi) (by linarith)

/-- In homogeneous rank five at most five copies are strictly fractional. -/
theorem fractional_rank_five {I : Type*} [Fintype I] (a : I → Fin 5 → ℝ)
    (x : Fin 5 → ℝ)
    (f : ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∑ i, t i • a i = x) :
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ (∑ i, t i • a i = x) ∧
      (Finset.univ.filter (fun i => 0 < t i ∧ t i < 1)).card ≤ 5 := by
  classical
  obtain ⟨t, ht, he, hh⟩ := fractional_columns_independent a x f
  refine ⟨t, ht, he, ?_⟩
  let J := Finset.univ.filter (fun i : I => 0 < t i ∧ t i < 1)
  have hJ : LinearIndepOn ℝ a (↑J : Set I) := by simpa [J] using hh
  have hJ' : LinearIndependent ℝ (fun i : J => a i) := hJ
  have h := hJ'.fintype_card_le_finrank
  simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] using h

end OdaXII

#print axioms OdaXII.fractional_columns_independent
#print axioms OdaXII.fractional_rank_five
