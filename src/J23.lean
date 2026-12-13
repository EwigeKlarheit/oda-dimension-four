import J22

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L


omit [Fintype I] in
theorem base {v : V} (hi : S.level i v = 0) :
    ∃ j ∈ T, S.level j v = 1 ∧ ∀ k ∈ T, k ≠ j → S.level k v = 0 := by
  classical
  have he : ∑ j ∈ T, S.level j v = 1 := by
    change ∑ j ∈ T, S.sl j v = 1
    rw [L.sum,show S.sl i v = 0 from hi,mul_zero,add_zero]
  have hn : ∃ j ∈ T, S.level j v ≠ 0 := by
    by_contra! h; rw [Finset.sum_eq_zero h] at he;omega
  obtain ⟨j,hj,hv⟩ := hn
  have hh := Finset.sum_erase_add T (fun k => S.level k v) hj
  rw [he] at hh;dsimp only at hh
  have nn (k) (_ : k ∈ T.erase j) := S.level_nonneg k v
  have he' : S.level j v = 1 := by
    have := Finset.sum_nonneg nn;have := S.level_nonneg j v;omega
  refine ⟨j,hj,he',fun k hk hn => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg nn).mp (by omega) k (Finset.mem_erase.mpr ⟨hn,hk⟩)

theorem label_present {j : I} (hj : j ∈ T) :
    ∃ v : V, S.level i v = 0 ∧ S.level j v = 1 := by
  obtain ⟨v,hi,h⟩ := S.separate_rows i j (by rintro rfl;exact L.omitRow hj)
  have hv := (S.level_zero _ _).mpr hi
  obtain ⟨k,_,_,he⟩ := L.base hv
  refine ⟨v,hv,?_⟩
  by_cases e : j=k
  · subst k;assumption
  have := he _ hj e;omega

theorem bound : T.card ≤ 4 := by
  classical
  obtain ⟨v,hi⟩ := S.touches i
  obtain ⟨j,hj,_,he⟩ := L.base ((S.level_zero _ _).mpr hi)
  have hx : insert i (T.erase j) ⊆ S.activeSet v := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact (S.active_eq _ _).mpr hi
    exact (S.active_eq _ _).mpr ((S.level_zero _ _).mp
        (he k (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1))
  have hh := Finset.card_le_card hx
  have hm : i ∉ T.erase j := fun h => L.omitRow (Finset.mem_erase.mp h).2
  rw [S.active_card,Finset.card_insert_of_notMem hm,Finset.card_erase_of_mem hj] at hh
  omega

end Label

end Oda.Concrete.Smooth

