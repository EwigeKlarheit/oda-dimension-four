import J82

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
theorem strong_label (h : S.correction z) : ∃ i b T, S.Label z i b T ∧ 2≤b := by
  classical
  obtain ⟨i,b,c,hi,hb,hc,h₀,he,ht⟩ := h
  let T := Finset.univ.filter (fun j => 0 < c j)
  have hh : i ∉ T := by simp [T,hc]; omega
  have hbound (j) (hj : j ∈ T) : c j = 1 := by
    have hs := (Finset.mem_filter.mp hj).2
    obtain ⟨v,hv,hv'⟩ := S.separate_rows i j (by rintro rfl; contradiction)
    have hnn (k : I) (_ : k ∈ Finset.univ) : 0 ≤ c k * S.level k v := by
      by_cases hk : k=i
      · rw [hk,(S.level_zero _ _).mpr hv,mul_zero]
      exact mul_nonneg (h₀ _ hk) (S.level_nonneg _ _)
    have ha := Finset.single_le_sum hnn (Finset.mem_univ j)
    have ha' : (∑ k, c k * S.level k v) = 1 := he v
    have := le_mul_of_one_le_right hs.le hv'
    omega
  have hrew (f : I → ℤ) : ∑ j ∈ T, f j = (∑ j, c j * f j) + b*f i := by
    let M := Finset.univ.erase i
    have hm : T ⊆ M := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,Finset.mem_univ _⟩
    calc
      _ = ∑ j ∈ T, c j * f j := by
        exact Finset.sum_congr rfl (fun j hj => by rw [hbound _ hj,one_mul])
      _ = ∑ j ∈ M, c j * f j := by
        apply Finset.sum_subset hm;intro j hj hn
        have hj' := h₀ j (Finset.mem_erase.mp hj).1
        simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hn
        rw [le_antisymm hn hj',zero_mul]
      _ = _ := by
        rw [← Finset.sum_erase_add _ (fun j => c j * f j) (Finset.mem_univ i),hc]
        unfold M;ring
  refine ⟨i,b,T,⟨hi,.inr hb,hh,fun x => ?_,?_⟩,hb⟩
  · simpa only [sl,he] using hrew (fun j => S.sl j x)
  simpa only [mul_comm (c _),ht] using hrew (S.D z)


theorem label_big (hd : ∀ j, 3 ≤ S.D z j) {T : Finset I} (L : S.Label z i b T)
    (hb : 2 ≤ b) : Split V z := by
  classical
  have := L.lower; have := L.bound
  rcases (show T.card=2 ∨ T.card=3 ∨ T.card=4 by omega) with ht|ht|ht
  · obtain ⟨j,l,hjl,he⟩ := Finset.card_eq_two.mp ht
    subst T
    exact (show S.Twin z i j l b from ⟨L,hjl,hd⟩).large hb
  · exact L.cardinal_three ht hd
  exact L.cardinal_four hd ht

theorem correction_split (hd : ∀ j, 3 ≤ S.D z j) (h : S.correction z) : Split V z := by
  obtain ⟨i,b,T,L,hb⟩ := strong_label h
  exact label_big hd L hb

end Oda.Concrete.Smooth

