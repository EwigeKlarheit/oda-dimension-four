import J29

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L


theorem allocate (hd : ∀ j, 3 ≤ S.D z j) :
    ∃ f : I → ℤ, (∀ j ∈ T, 1 ≤ f j ∧ f j ≤ S.D z j - 1) ∧
      ∑ j ∈ T, f j = 1 + b * (S.D z i-2) := by
  classical
  obtain ⟨h₁,h₂⟩ := L.headroom hd
  apply distribute T (fun j => S.D z j - 1)
  · intro j _;have := hd j;omega
  · rcases (show S.D z i = 3 ∨ S.D z i = 4 by have := hd i;have := L.small;omega) with h|h
    · rw [h]; norm_num;exact h₂ h
    rw [h];norm_num;linarith
  rw [Finset.sum_sub_distrib,L.total,Finset.sum_const,nsmul_eq_mul];linarith

theorem realize {v : V} (hi : S.level i v = 0) (t : ℤ) (f : I → ℤ)
    (hf : ∑ j ∈ T, f j = 1+b*t) :
    ∃ x, S.sl i x = t ∧ (∀ j ∈ T, S.sl j x = f j) ∧
    ∀ j, S.level j v = 0 → j ≠ i → j ∉ T → S.sl j x = f j := by
  classical
  let g := fun j => if j = i then t else f j
  let d := S.chartPoint v g
  have hx : S.sl i d = t := (S.chartPoint_sl v g _ hi).trans (if_pos rfl)
  have he (j) (hj : S.level j v = 0) (hn : j ≠ i) : S.sl j d = f j :=
    (S.chartPoint_sl v g _ hj).trans (if_neg hn)
  refine ⟨d,hx,?_,fun j hj hn _ => he j hj hn⟩
  obtain ⟨k,hk,_,hh⟩ := L.base hi
  have hs : (∑ j ∈ T.erase k, S.sl j d) = ∑ j ∈ T.erase k, f j := by
    apply Finset.sum_congr rfl;intro j hj
    obtain ⟨hm,ht⟩ := Finset.mem_erase.mp hj
    exact he _ (hh _ ht hm) (by rintro rfl;exact L.omitRow ht)
  intro j hj
  by_cases h : j=k
  · subst j
    have hl := L.sum d
    rw [hx,←hf,← Finset.sum_erase_add _ _ hk,hs] at hl
    rw [←Finset.sum_erase_add T f hk] at hl;omega
  exact he _ (hh _ hj h) (by rintro rfl;exact L.omitRow hj)

end Label

end Oda.Concrete.Smooth

