import J42

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j k : I} {v w : V} {x y d : L4} {t : ℤ}


def narrowCost (S : Smooth V I) (i : I) (v : V) (x : L4) :=
  ∀ j, S.level j v = 0 → j ≠ i → S.sl j x ≤ 1 ∧
    (S.sl j x ≠ 0 → ∀ r, S.level r v = 0 → r ≠ i → r ≠ j → S.sl r x = 0)

theorem rise_costs (hi : S.level i v = 0) {T : I → Prop} (ht : S.climb i T) :
    ∃ d, Site V 1 d ∧ 2 ≤ S.sl i d ∧ S.narrowCost i v d ∧
      ∀ j, j ≠ i → S.level j v = 0 → T j → S.sl j d = 0 := by
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i ((S.level_zero _ _).mp hi)
  have he : S.level i w = k := by
    rw [level,hw,map_add,map_zsmul,S.coeff_unit hi,zsmul_eq_mul,Int.cast_id]
    unfold level at hi;omega
  have hz (j) (hj : j ≠ i) (h : S.level j v = 0) : S.level j w = 0 :=
    S.base_edge h ((S.level_zero _ _).mp hi) (Ne.symm hj) hw
  by_cases h : 2 ≤ k
  · refine ⟨w,one_site.mpr (vertex w),h.trans he.ge,?_,fun j hj h' _ => hz _ hj h'⟩
    intro j h' hj;rw [show S.sl j w = 0 from hz _ hj h'];simp
  obtain ⟨d,hd,hd',hd''⟩ := ht
  have hh : S.deficit w (S.row i) d ≥ 1 := by
    rw [S.deficit_eq];unfold sl at hd';unfold level at he;omega
  have hex : ∃ r, 0 < S.speed w (S.row i) r * S.sl r d := by
    by_contra! hn
    have he : S.deficit w (S.row i) d ≤ 0 := Finset.sum_nonpos (fun r _ => hn r)
    omega
  obtain ⟨r,hr⟩ := hex
  have hr₂ := pos_of_mul_pos_left hr ((S.sl_iff d).mp hd r)
  have hr₃ : ¬T r := by intro h;rw [hd'' _ h,mul_zero] at hr;omega
  refine ⟨_,S.unit_site w r,?_,?_,?_⟩
  · rw [S.sl_add];unfold speed at hr₂;change S.level i w - _ ≥ _;omega
  · intro j hj' hj
    by_cases h' : j=r
    · subst j;rw [show S.sl r (w.val + S.step w r) = 1 from S.first_main (hz _ hj hj')]
      exact ⟨le_rfl,fun _ k hk hn he => S.first_kept (hz _ hn hk) he⟩
    rw [show S.sl j (w.val + S.step w r) = 0 from S.first_kept (hz _ hj hj') h'];simp
  intro j hj hj' h₁
  exact S.first_kept (hz _ hj hj') (by rintro rfl;contradiction)

end Oda.Concrete.Smooth

