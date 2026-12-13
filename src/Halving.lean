import Geometry
import BoxRank

open scoped BigOperators
namespace OdaXII
set_option autoImplicit false

theorem one_or_zero (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (h : ¬ (0 < x ∧ x < 1)) :
    x = 0 ∨ x = 1 := by
  by_cases h₀ : x = 0
  · exact Or.inl h₀
  · right
    have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h₀)
    have hh : ¬ x < 1 := fun hh => h ⟨hp, hh⟩
    exact le_antisymm hx.2 (le_of_not_gt hh)

private theorem complementary_fractions (x : ℝ) :
    (0 < 1 - x ∧ 1 - x < 1) ↔ (0 < x ∧ x < 1) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

/-- Actual-copy symmetric halving. Every fractional mass is integral after
the degree-one occurrences are removed. Their two degrees sum to at most
five, so at least one may be handled by 2-normality. -/
theorem half_of_twoNormal {V : Finset L4} (hN : TwoNormal V) (h : L5)
    (h2 : (2 : ℕ) • h ∈ S V) : h ∈ S V := by
  classical
  obtain ⟨l, hl, he⟩ := AddSubmonoid.exists_list_of_mem_closure h2
  let I := Fin l.length
  let a : I → L5 := l.get
  have ha (i : I) : a i ∈ Generators V := hl _ (List.get_mem l i)
  have haSum : ∑ i, a i = (2 : ℕ) • h := by
    calc
      ∑ i, a i = (List.ofFn a).sum := List.sum_ofFn.symm
      _ = l.sum := congrArg List.sum (List.ofFn_get l)
      _ = _ := he
  have haSum' : ∑ i, embed5 (a i) = (2 : ℕ) • embed5 h := by
    rw [← map_sum, haSum, map_nsmul]
  let oneHalf : ℝ := 1 / 2
  have hf : ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      ∑ i, t i • embed5 (a i) = embed5 h := by
    refine ⟨fun _ => oneHalf, fun _ => by norm_num [oneHalf], ?_⟩
    rw [← Finset.smul_sum, haSum', two_nsmul, smul_add, ← add_smul]
    norm_num [oneHalf]
  obtain ⟨t, hbox, ht, hI⟩ := fractional_columns_independent (fun i => embed5 (a i)) (embed5 h) hf
  let c : I → ℝ := fun i => 1 - t i
  have hcBox (i : I) : 0 ≤ c i ∧ c i ≤ 1 := by
    dsimp [c]
    exact ⟨sub_nonneg.mpr (hbox i).2, sub_le_self _ (hbox i).1⟩
  have hc : ∑ i, c i • embed5 (a i) = embed5 h := by
    simp only [c, sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [haSum', ht, two_nsmul, add_sub_cancel_right]
  let unit (u : I → ℝ) : L5 := ∑ i, if u i = 1 then a i else 0
  let residual (u : I → ℝ) : L5 := h - unit u
  let f (u : I → ℝ) (i : I) : ℝ := if 0 < u i ∧ u i < 1 then u i else 0
  have hunit (u : I → ℝ) : unit u ∈ S V := by
    apply sum_mem
    intro i _
    split
    next => exact generator_mem (ha i)
    next => exact (S V).zero_mem
  have hcombine (u : I → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
      (hue : ∑ i, u i • embed5 (a i) = embed5 h) :
      ∑ i, f u i • embed5 (a i) = embed5 (residual u) := by
    rw [show residual u = h - unit u from rfl, map_sub, ← hue]
    unfold unit
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < u i ∧ u i < 1
    · have hne : u i ≠ 1 := ne_of_lt hi.2
      simp [f, hi, hne]
    · rcases one_or_zero (u i) (hu i) hi with h | h <;> simp [f, h]
  have hcon (u : I → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
      (hue : ∑ i, u i • embed5 (a i) = embed5 h) : Cone V (residual u) := by
    apply cone_of_weights Finset.univ (fun i _ => ha i) _ (hcombine u hu hue)
    intro i _
    exact ite_nonneg (hu i).1 (le_refl 0)
  let J := Finset.univ.filter (fun i : I => 0 < t i ∧ t i < 1)
  have hJ : LinearIndepOn ℝ (fun i => embed5 (a i)) (↑J : Set I) := by
    simpa [J] using hI
  have hbound : J.card ≤ 5 := by
    have hJ' : LinearIndependent ℝ (fun i : J => embed5 (a i)) := hJ
    have h := hJ'.fintype_card_le_finrank
    rw [Fintype.card_coe] at h
    simpa [R5, R4, Module.finrank_prod, Module.finrank_pi] using h
  have hdeg (u : I → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
      (hue : ∑ i, u i • embed5 (a i) = embed5 h) :
      ∑ i, f u i = ((residual u).1 : ℝ) :=
    weights_degree Finset.univ (fun i _ => (ha i).1) (hcombine u hu hue)
  have htdeg := hdeg t hbox ht
  have hcdeg := hdeg c hcBox hc
  have htot : ((residual t).1 : ℝ) + ((residual c).1 : ℝ) = (J.card : ℝ) := by
    rw [← htdeg, ← hcdeg, ← Finset.sum_add_distrib]
    have hEach (i : I) : f t i + f c i = if 0 < t i ∧ t i < 1 then 1 else 0 := by
      by_cases hi : 0 < t i ∧ t i < 1
      · have hc' : 0 < c i ∧ c i < 1 := (complementary_fractions (t i)).2 hi
        simp [f, hi, hc', c]
      · have hc' : ¬ (0 < c i ∧ c i < 1) :=
          fun h => hi ((complementary_fractions (t i)).1 h)
        simp [f, hi, hc']
    simp_rw [hEach]
    rw [← Finset.sum_filter]
    simp [J]
  have htot' : (residual t).1 + (residual c).1 = (J.card : ℤ) := by exact_mod_cast htot
  have hchoose : (residual t).1 ≤ 2 ∨ (residual c).1 ≤ 2 := by omega
  rcases hchoose with htLow | hcLow
  · have hr := low_mem hN (hcon t hbox ht) htLow
    have hres : residual t + unit t = h := sub_add_cancel _ _
    exact hres ▸ (S V).add_mem hr (hunit t)
  · have hr := low_mem hN (hcon c hcBox hc) hcLow
    have hres : residual c + unit c = h := sub_add_cancel _ _
    exact hres ▸ (S V).add_mem hr (hunit c)

end OdaXII

#print axioms OdaXII.half_of_twoNormal
