import K62

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

theorem realize (hi : S.level i v = 0) (t : ℤ) (f : I → ℤ)
    (hf : ∑ j ∈ T, f j = 1+t) :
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


omit [Fintype I] in
theorem zero_sum (d : L4) : ∑ j ∈ T, S.row j d = S.row i d := by
  have he := L.sum d
  have hh := L.sum 0
  unfold sl at he hh
  simp only [map_zero,sub_zero] at hh
  rw [Finset.sum_sub_distrib,hh] at he
  linarith

omit [Fintype I] in
theorem warp_all (hi : S.level i v = 0) (hj : j ∈ T) : S.sl j (S.warp i v) = 0 := by
  classical
  obtain ⟨l,hl,_,he⟩ := L.base hi
  by_cases h : j=l
  · subst j
    have hh := L.sum (S.warp i v)
    rw [warp_zero hi,Finset.sum_eq_single_of_mem l hl (fun k hk hn =>
      warp_hold (he k hk hn) (by rintro rfl;exact L.omitRow hk))] at hh;omega
  exact warp_hold (he _ hj h) (by rintro rfl;exact L.omitRow hj)

theorem warp_labels (hi : S.level i v = 0) (hj : j∈T) :
    ∃ w : V, S.level i w=0 ∧ S.level j w=1 ∧ S.warp i w=S.warp i v := by
  obtain ⟨w,hw,hj',he⟩ := L.change_label hi hj
  refine ⟨w,hw,hj',S.sl_ext v ?_⟩
  intro l hl
  by_cases h : l=i
  · subst l;rw [warp_zero hi,warp_zero hw]
  by_cases ht : l∈T
  · rw [L.warp_all hi ht,L.warp_all hw ht]
  have hu := extra_iff.mp (he.symm ▸ (extra_iff.mpr ⟨hl,h,ht⟩) : l∈extra S i T w)
  rw [warp_hold hu.1 h,warp_hold hl h]

end Collar

end Oda.Concrete.Smooth

