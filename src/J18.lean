import J17

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def sl (S : Smooth V I) (j : I) (x : L4) := S.height j - S.row j x

structure Label (S : Smooth V I) (z : L4) (i : I) (b : ℤ) (T : Finset I) : Prop where
  small : S.D z i ≤ 4
  coeff : (S.D z i = 4 ∧ 1 ≤ b) ∨ 2 ≤ b
  omitRow : i ∉ T
  sum (d : L4) : ∑ j ∈ T, S.sl j d = 1 + b*S.sl i d
  total : ∑ j ∈ T, S.D z j = 2+b*S.D z i

def hasLabel (S : Smooth V I) (z : L4) := ∃ i b T, S.Label z i b T

omit [Fintype I] in
theorem sl_add (S : Smooth V I) (j : I) (x y : L4) :
    S.sl j (x+y) = S.sl j x - S.row j y := by unfold sl;rw [map_add];omega

omit [Fintype I] in
theorem sl_sub (S : Smooth V I) (j : I) (x : L4) :
    S.sl j (z-x) = S.D z j - S.sl j x := by unfold sl D;rw [map_sub];omega

theorem correction_label (h : S.correction z) : S.hasLabel z := by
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
  refine ⟨i,b,T,hi,.inr hb,hh,fun x => ?_,?_⟩
  · simpa only [sl,he] using hrew (fun j => S.sl j x)
  simpa only [mul_comm (c _),ht] using hrew (S.D z)

end Oda.Concrete.Smooth

