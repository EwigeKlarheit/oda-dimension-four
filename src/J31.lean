import J30

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L


def extra (S : Smooth V I) (i : I) (T : Finset I) (v : V) := by
  classical
  exact (S.activeSet v).filter (fun j => j ≠ i ∧ j ∉ T)

omit L in
theorem extra_iff {j : I} {v : V} :
    j ∈ extra S i T v ↔ S.level j v = 0 ∧ j ≠ i ∧ j ∉ T := by
  simp [extra,activeSet]

theorem extra_count {v : V} (hi : S.level i v = 0) :
    (extra S i T v).card + T.card = 4 := by
  classical
  obtain ⟨j,hj,h₁,he⟩ := L.base hi
  have hm : i ∉ T.erase j := fun h => L.omitRow (Finset.mem_erase.mp h).2
  have ht : S.activeSet v = extra S i T v ∪ insert i (T.erase j) := by
    ext k
    simp only [S.active_eq,← S.level_zero,Finset.mem_union,extra_iff,Finset.mem_insert,Finset.mem_erase]
    by_cases h : k=i
    · subst k;simp [hi]
    by_cases h' : k=j
    · subst k;simp [h,h₁,hj]
    by_cases h'' : k ∈ T
    · simp [h,h',h'',he _ h'' h']
    simp [h,h'']
  have hh : Disjoint (extra S i T v) (insert i (T.erase j)) := by
    apply Finset.disjoint_left.mpr;intro k hk hk'
    obtain ⟨_,ha,hb⟩ := extra_iff.mp hk
    exact hb (Finset.mem_erase.mp ((Finset.mem_insert.mp hk').resolve_left ha)).2
  have hl := S.active_card v
  rw [ht,Finset.card_union_of_disjoint hh,Finset.card_insert_of_notMem hm,
    Finset.card_erase_of_mem hj] at hl
  have := L.lower;omega

theorem cardinal_four (hd : ∀ j, 3 ≤ S.D z j) (h : T.card = 4) : Split V z := by
  have hall (j) (hj : S.adjacent i j) : j ∈ T := by
    obtain ⟨⟨v,hi,ht⟩,hn⟩ := hj
    by_contra hh
    have hp := Finset.card_pos.mpr (show (extra S i T v).Nonempty from
      ⟨j,extra_iff.mpr ⟨ht,hn,hh⟩⟩)
    have := L.extra_count hi;omega
  obtain ⟨v,hv⟩ := S.touches i
  obtain ⟨f,hf,he⟩ := L.allocate hd
  obtain ⟨x,hx,hx',_⟩ := L.realize ((S.level_zero _ _).mpr hv) _ _ he
  have := L.small;have := hd i
  refine ⟨x,z-x,inner_closure hd (i:=i) (by omega) ?_,
    inner_closure hd (i:=i) (.inr (by rw [S.sl_sub,hx];omega)) ?_,by abel⟩
  · intro j hj;rw [hx' _ (hall _ hj)];exact (hf _ (hall _ hj)).1
  intro j hj;rw [S.sl_sub,hx' _ (hall _ hj)];have := hf _ (hall _ hj);omega

end Label

end Oda.Concrete.Smooth

