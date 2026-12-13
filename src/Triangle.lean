import Unique

/-! Degree-two decomposition on any lattice triangle, in the ambient
lattice of the four-polytope. Descend on the common denominator, not
on an area or a triangulation. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Triangle
open OdaXII Oda.Assembly

variable {V : Finset L4} {A : Type} [Fintype A] {z : L4}

theorem gen {a : A → L5} (ha : ∀ i, a i ∈ Generators V)
    {h : L5} (hh : h.1 = 1) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∑ i, p i • embed5 (a i) = embed5 h) : h ∈ Generators V := by
  refine ⟨hh,?_⟩
  rcases cone_of_weights _ (fun i _ => ha i) (fun i _ => hp i) he with h₀|⟨k,_,hk,hs⟩
  · simp [h₀] at hh
  have hk' : k = 1 := by omega
  rwa [hk'] at hs

theorem peel {a : A → L5} (ha : ∀ i, a i ∈ Generators V)
    (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i • embed5 (a i) = embed5 (2,z))
    (k : A) (hk : 1 ≤ w k) : Split V z := by
  classical
  let c := fun i => w i - if i = k then 1 else 0
  have hn (i) : 0 ≤ c i := by
    by_cases h : i = k
    · simp [c,h,hk]
    simp [c,h,hw i]
  have hf : ((2,z) - a k : L5).1 = 1 := by simp [(ha k).1]
  have hi := gen ha hf c hn (by
    simp only [c,sub_smul,Finset.sum_sub_distrib,hw',map_sub]
    simp [ite_smul])
  exact ⟨(a k).2,z-(a k).2,(ha k).2,hi.2,add_sub_cancel _ _⟩

theorem complement {a : A → L5} (na : Fintype.card A = 3)
    (ha : ∀ i, a i ∈ Generators V)
    (w : A → ℝ) (hw : ∀ i, w i ≤ 1) (hw' : ∑ i, w i • embed5 (a i) = embed5 (2,z)) :
    ((∑ i, a i) - (2,z) : L5) ∈ Generators V := by
  have hf : ((∑ i, a i) - (2,z) : L5).1 = 1 := by
    simp [Prod.fst_sum,fun i => (ha i).1,na]
  apply gen ha hf (fun i => 1-w i) (fun i => sub_nonneg.mpr (hw i))
  simp only [sub_smul,one_smul,Finset.sum_sub_distrib,hw',map_sub,map_sum]

theorem descend (h : L5)
    (a : A → L5) (c : A → ℕ) (b : ℕ)
    (he : ∑ i, c i • a i = b • h)
    (k : A) (hk : ∀ i, c k ≤ c i) (hb : c k < b) [DecidableEq A] :
    let a' := fun i => if i = k then (∑ l, a l) - h else a i
    let c' := fun i => if i = k then c k else c i-c k
    ∑ i, c' i • a' i = (b-c k) • h := by
  intro a' c'
  have hs (i) : c' i • a' i = c i • a i - c k • a i +
      if i = k then c k • ((∑ l, a l) - h) else 0 := by
    by_cases hh : i = k
    · simp [a',c',hh]
    simp only [a',c',if_neg hh,sub_nsmul _ (hk i),add_zero,sub_eq_add_neg]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,he,← Finset.smul_sum,sub_nsmul _ hb.le]
  simp [smul_sub]
  abel

theorem lower (na : Fintype.card A ≤ 3) {b : ℕ} (hb : 0 < b) (c : A → ℕ)
    (hc : ∀ i, c i < b) (hs : ∑ i, c i = 2*b) :
    Fintype.card A = 3 ∧ ∀ i, 0 < c i := by
  classical
  have h (s : Finset A) (hn : s.card ≤ 2) : ∑ i ∈ s, c i < 2*b := by
    have hl := Finset.sum_le_card_nsmul s c (b-1) (fun i _ => Nat.le_sub_one_of_lt (hc i))
    rw [smul_eq_mul] at hl
    exact hl.trans_lt ((Nat.mul_le_mul_right (b-1) hn).trans_lt (by omega))
  constructor
  · by_contra! h'
    have h₀ := h Finset.univ (by rw [Finset.card_univ]; omega)
    omega
  intro i
  have h₀ := h (Finset.univ.erase i) (by rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]; omega)
  have := Finset.sum_erase_add _ c (Finset.mem_univ i)
  omega

theorem finite (na : Fintype.card A ≤ 3) (b : ℕ) (hb : 0 < b)
    (a : A → L5) (c : A → ℕ) (ha : ∀ i, a i ∈ Generators V)
    (he : ∑ i, c i • a i = b • ((2:ℤ),z)) : Split V z := by
  classical
  induction b using Nat.strong_induction_on generalizing a c with
  | h b ih =>
    have hs : ∑ i, c i = 2*b := by
      have h := congrArg Prod.fst he
      simp only [Prod.fst_sum] at h
      change (∑ i, c i • (a i).1) = b • (2:ℤ) at h
      simp only [fun i => (ha i).1,nsmul_eq_mul,mul_one] at h
      exact_mod_cast h.trans (mul_comm _ _)
    let w := fun i => (c i:ℝ)/(b:ℝ)
    have hw : ∑ i, w i • embed5 (a i) = embed5 ((2:ℤ),z) := by
      have h := congrArg embed5 he
      rw [map_sum,map_nsmul] at h
      simp_rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ] at h
      have hr : (b:ℝ) • (∑ i, w i • embed5 (a i)) = (b:ℝ) • embed5 ((2:ℤ),z) := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul,w,mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
        exact h
      exact (smul_right_injective _ (by positivity : (b:ℝ) ≠ 0)) hr
    by_cases hbig : ∃ i, b ≤ c i
    · obtain ⟨i,hi⟩ := hbig
      exact peel ha w (fun j => by unfold w; positivity) hw i
        ((one_le_div (by positivity : (0:ℝ)<b)).mpr (by exact_mod_cast hi))
    push Not at hbig
    obtain ⟨hna,hc⟩ := lower na hb c hbig hs
    have ht := complement hna ha w (fun i =>
      (div_le_one (by positivity : (0:ℝ)<b)).mpr (by exact_mod_cast (hbig i).le)) hw
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ c (Finset.card_pos.mp (by
      rw [Finset.card_univ,hna]; decide))
    have hd := descend _ _ _ _ he k (fun i => hk i (Finset.mem_univ _)) (hbig k)
    refine ih (b - c k) (Nat.sub_lt hb (hc k)) (Nat.sub_pos_of_lt (hbig k)) _ _ ?_ hd
    intro i
    split
    · exact ht
    exact ha i

end Oda.Concrete.Triangle
