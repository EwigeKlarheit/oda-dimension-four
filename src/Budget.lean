import Quadrature
import Mathlib.Data.Fintype.Card

noncomputable section
set_option autoImplicit false
namespace Oda.Parity

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Abstract the use of rank in the threshold argument. Every all-high-score
sublist must fit under the first rank(S) thresholds. This permits repetitions. -/
structure RankData (mass score : ι → ℝ) (cap : Fin n → ℝ) where
  rk : Finset ι → ℕ
  dim : ∀ T, rk T ≤ n
  total : ∀ T, ∑ i ∈ T, mass i ≤ (rk T : ℝ)
  threshold : ∀ T, ∀ k : Fin n, k.val < rk T → ∀ a : ℝ, 0 ≤ a →
    (∀ i ∈ T, a < score i) → a < cap k

variable {mass score : ι → ℝ} {cap : Fin n → ℝ}

theorem RankData.superlevel (D : RankData mass score cap) (x : ℝ) (hx : 0 ≤ x) :
    (∑ i, mass i * cut (score i) x) ≤ ∑ k, cut (cap k) x := by
  classical
  let T := Finset.univ.filter (fun i => x < score i)
  let S := Finset.univ.filter (fun k => x < cap k)
  have hleft : (∑ i, mass i * cut (score i) x) = ∑ i ∈ T, mass i := by
    simp [T, Finset.sum_filter, cut, mul_ite]
  have hright : (∑ k, cut (cap k) x) = (S.card:ℝ) := by
    simp [S, cut]
  rw [hleft, hright]
  refine (D.total T).trans ?_
  have hcard : (Finset.univ : Finset (Fin (D.rk T))).card ≤ S.card := by
    let f : Fin (D.rk T) → Fin n := fun j => ⟨j.val, j.isLt.trans_le (D.dim T)⟩
    apply Finset.card_le_card_of_injOn f
    · intro j _
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, D.threshold T (f j) j.isLt x hx
        (fun i hi => (Finset.mem_filter.mp hi).2)⟩
    · intro i _ j _ he
      exact Fin.ext (congrArg (@Fin.val n) he)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- Finite layer-cake bound. R9 §6; use caps 1/Hᵢ. -/
theorem RankData.budget (D : RankData mass score cap)
    (hs : ∀ i, 0 ≤ score i) (hc : ∀ k, 0 ≤ cap k) :
    (∑ i, mass i * score i) ≤ ∑ k, cap k := by
  classical
  let S := Finset.univ.image score ∪ Finset.univ.image cap
  let u := (∑ i, score i) + ∑ k, cap k
  have hs0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hs i)
  have hc0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hc i)
  have hS : ∀ t ∈ S, 0 ≤ t ∧ t ≤ u := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hs i, (Finset.single_le_sum (fun j _ => hs j) hi).trans (le_add_of_nonneg_right hc0)⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hc k, (Finset.single_le_sum (fun j _ => hc j) hk).trans (le_add_of_nonneg_left hs0)⟩
  obtain ⟨F, hF⟩ := quadrature S 0 u (add_nonneg hs0 hc0) hS
  let f (i : ι) (x : ℝ) := mass i * cut (score i) x
  let g (k : Fin n) (x : ℝ) := cut (cap k) x
  have hleft (i : ι) : F (f i) = mass i * score i := by
    change F (fun x => mass i * cut (score i) x) = _
    rw [avg_scale, hF.tails (score i)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)), sub_zero]
  have hright (k : Fin n) : F (g k) = cap k := by
    change F (cut (cap k)) = _
    rw [hF.tails (cap k)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)), sub_zero]
  have h := hF.mono (fun x => ∑ i, f i x) (fun x => ∑ k, g k x)
    (fun x hx _ => D.superlevel x hx)
  rw [avg_sum Finset.univ f, avg_sum Finset.univ g] at h
  simpa only [hleft, hright] using h

end Oda.Parity

