import Arithmetic
import Halving
import Rational
import Mathlib.Analysis.Convex.Caratheodory

open scoped BigOperators
namespace OdaXII
set_option autoImplicit false

/-- Real Carathéodory support for a positive integral degree, lifted to
actual homogeneous lattice generators. -/
theorem positive_independent_support {V : Finset L4} {k : ℕ} {z : L4}
    (hk : 0 < k) (hz : Site V k z) :
    ∃ (I : Type) (_ : Fintype I), ∃ (a : I → L5) (w : I → ℝ),
      (∀ i, a i ∈ Generators V) ∧ (∀ i, 0 < w i) ∧
      LinearIndependent ℝ (fun i => embed5 (a i)) ∧
      ∑ i, w i • embed5 (a i) = embed5 ((k : ℤ), z) := by
  obtain ⟨p, hp, hzp⟩ := hz
  obtain ⟨I, fintypeI, v, w, hv, hind, hw, hsum, hvec⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hv' : ∀ i, ∃ x ∈ V, embed4 x = v i := fun i => hv ⟨i, rfl⟩
  choose x hxV hx using hv'
  let a : I → L5 := fun i => (1, x i)
  refine ⟨I, fintypeI, a, fun i => k * w i, fun i => generator_of_vertex (hxV i),
    fun i => mul_pos (by exact_mod_cast hk) (hw i), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro y hy i
    have hd : ∑ j, y j = 0 := by
      have hd := congrArg Prod.fst hy
      simpa [embed5, a, Prod.fst_sum] using hd
    have hs : ∑ j, y j • v j = 0 := by
      have hs := congrArg Prod.snd hy
      simpa [embed5, a, hx, Prod.snd_sum] using hs
    exact hind.eq_zero_of_sum_eq_zero hd hs i (Finset.mem_univ i)
  · apply Prod.ext
    · simp [embed5, a, Prod.fst_sum, ← Finset.mul_sum, hsum]
    · have hz' : (k : ℝ) • p = embed4 z := hzp
      simp only [Prod.snd_sum, Prod.smul_snd]
      change (∑ i, ((k : ℝ) * w i) • embed4 (x i)) = embed4 z
      simp_rw [hx, mul_smul]
      rw [← Finset.smul_sum, hvec]
      exact hz'

private theorem site_of_cone_pos {V : Finset L4} {h : L5} {k : ℕ} (hk : 0 < k)
    (hd : h.1 = k) (hc : Cone V h) : Site V k h.2 := by
  rcases hc with hz | ⟨l, _, hh, hs⟩
  · rw [hz] at hd
    simp at hd
    omega
  · have he : l = k := by omega
    exact he ▸ hs

/-- Adjacent natural lifts of a point represented by strictly positive
rational coefficients. The second lift uses the integral complement itself,
not cancellation in a presumed saturated monoid. -/
theorem consecutive_lifts {V : Finset L4} {I : Type*} [Fintype I]
    (h : L5) (a : I → L5) (w : I → ℝ)
    (ha : ∀ i, a i ∈ Generators V) (hp : ∀ i, 0 < w i)
    (hi : LinearIndependent ℝ (fun i => embed5 (a i)))
    (hw : ∑ i, w i • embed5 (a i) = embed5 h)
    (hW : (∑ i, a i) - h ∈ S V) :
    ∃ b : ℕ, 2 ≤ b ∧ b • h ∈ S V ∧ (b - 1) • h ∈ S V := by
  obtain ⟨q, hq⟩ := rational_coefficients a h w hi hw
  have hpq (i : I) : 0 < q i := by
    have h : (0 : ℝ) < (q i : ℝ) := (hq i).symm ▸ hp i
    exact_mod_cast h
  obtain ⟨b, c, hb, hc, he⟩ := common_positive_denominator q hpq
  have heR (i : I) : (b : ℝ) * w i = (c i : ℝ) := by
    rw [← hq]
    exact_mod_cast he i
  have heS : b • h = ∑ i, c i • a i := by
    apply embed5_injective
    rw [map_nsmul, map_sum, ← hw]
    simp_rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [Finset.smul_sum]
    simp_rw [smul_smul, heR]
  refine ⟨b, hb, ?_, ?_⟩
  · rw [heS]
    exact sum_mem (fun i _ => (S V).nsmul_mem (generator_mem (ha i)) (c i))
  · let W : L5 := (∑ i, a i) - h
    have hsum : ∑ i, ((c i - 1) • a i) = (∑ i, c i • a i) - ∑ i, a i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sub_nsmul (a i) (Nat.one_le_of_lt (hc i)), one_nsmul, sub_eq_add_neg]
    have heSmall : W + (∑ i, (c i - 1) • a i) = (b - 1) • h := by
      rw [hsum, ← heS, sub_nsmul h (show 1 ≤ b by omega), one_nsmul]
      dsimp [W]
      abel
    rw [← heSmall]
    exact (S V).add_mem hW (sum_mem (fun i _ => (S V).nsmul_mem (generator_mem (ha i)) (c i - 1)))

/-- The least-degree-hole argument uses actual lattice generators, not
arbitrary extra integer points or a class-dependent hypothesis. -/
theorem all_positive_degrees {V : Finset L4} (hN : TwoNormal V) :
    ∀ k > 0, ∀ z, Site V k z → ((k : ℤ), z) ∈ S V := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk z hz
    let h : L5 := ((k : ℤ), z)
    change h ∈ S V
    by_contra hhole
    have hk3 : 3 ≤ k := by
      by_contra ht
      exact hhole (low_mem hN (Or.inr ⟨k, hk, rfl, hz⟩) (by dsimp [h]; omega))
    obtain ⟨I, _, a, w, ha, hw, hInd, he⟩ := positive_independent_support hk hz
    have hcard : Fintype.card I ≤ 5 := by
      simpa [R5, R4, Module.finrank_prod, Module.finrank_pi] using hInd.fintype_card_le_finrank
    have hSmall (i : I) : w i < 1 := by
      by_contra hnot
      let d : I → ℝ := fun j => if j = i then 1 else 0
      let g : L5 := h - a i
      have hnon (j : I) : 0 ≤ w j - d j := by
        by_cases hji : j = i
        · subst j
          simp [d, sub_nonneg, le_of_not_gt hnot]
        · simpa [d, hji] using (hw j).le
      have hsum : ∑ j, d j • embed5 (a j) = embed5 (a i) := by
        simp [d, ite_smul]
      have hcon : Cone V g := by
        apply cone_of_weights Finset.univ (fun j _ => ha j) (fun j _ => hnon j)
        simp only [sub_smul, Finset.sum_sub_distrib, he, hsum, g, map_sub]; rfl
      have hdeg : g.1 = ((k - 1 : ℕ) : ℤ) := by
        change ((k : ℤ) - (a i).1) = _
        rw [(ha i).1]
        omega
      have hm0 := ih (k - 1) (by omega) (by omega) g.2
        (site_of_cone_pos (by omega) hdeg hcon)
      have hhg : (((k - 1 : ℕ) : ℤ), g.2) = g := Prod.ext hdeg.symm rfl
      have hm : g ∈ S V := hhg ▸ hm0
      have hadd : g + a i = h := sub_add_cancel _ _
      exact hhole (hadd ▸ (S V).add_mem hm (generator_mem (ha i)))
    let W : L5 := (∑ i, a i) - h
    have hWeq : ∑ i, (1 - w i) • embed5 (a i) = embed5 W := by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib, W, map_sub, map_sum, he]; rfl
    have hWcone : Cone V W := cone_of_weights Finset.univ (fun i _ => ha i)
      (fun i _ => sub_nonneg.mpr (hSmall i).le) hWeq
    have hWdeg : W.1 ≤ 2 := by
      have he' : W.1 = (Fintype.card I : ℤ) - k := by
        simp [W, h, Prod.fst_sum, show ∀ i, (a i).1 = 1 from fun i => (ha i).1]
      rw [he']
      omega
    have hWin := low_mem hN hWcone hWdeg
    obtain ⟨b, hb, h1, h2⟩ := consecutive_lifts h a w ha hw hInd he hWin
    exact hhole (dyadic_descent (S V) (half_of_twoNormal hN) h b hb h1 h2)

/-- ODA-XII: for the actual real convex hull of any finite subset of ℤ⁴,
degree-two lattice decomposition implies integral decomposition in every
positive degree.  In particular no smoothness is assumed. -/
theorem idp_of_twoNormal (V : Finset L4) : TwoNormal V → IDP V := by
  intro hN k hk z hz
  exact site_list_of_mem (all_positive_degrees hN k hk z hz)

end OdaXII

#check OdaXII.idp_of_twoNormal
#print OdaXII.Site
#print OdaXII.TwoNormal
#print OdaXII.IDP
#print axioms OdaXII.positive_independent_support
#print axioms OdaXII.consecutive_lifts
#print axioms OdaXII.all_positive_degrees
#print axioms OdaXII.idp_of_twoNormal
