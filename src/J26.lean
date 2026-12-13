import J25

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {v : V} {i : I}

def climb (S : Smooth V I) (i : I) (T : I → Prop) := ∃ d : L4, Site V 1 d ∧
  2 ≤ S.sl i d ∧ ∀ j, T j → S.sl j d = 0

theorem climb_chart (hv : S.level i v = 0) {T : I → Prop} (ht : S.climb i T) :
    ∃ d, Site V 1 d ∧ 2 ≤ S.sl i d ∧ ∀ j, j ≠ i → S.level j v = 0 →
      S.sl j d ≤ 1 ∧ (T j → S.sl j d = 0) := by
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v i ((S.level_zero _ _).mp hv)
  have he : S.level i w = k := by
    rw [level,hw,map_add,map_zsmul,S.coeff_unit hv,zsmul_eq_mul,Int.cast_id]
    unfold level at hv;omega
  have hz (j) (hj : j ≠ i) (h : S.level j v = 0) : S.level j w = 0 := by
    rw [level,hw,map_add,map_zsmul,S.coeff_zero h hj,smul_zero,add_zero];exact h
  by_cases h : 2 ≤ k
  · exact ⟨w,one_site.mpr (vertex w),h.trans he.ge, fun j hj h' => by
      rw [show S.sl j w = 0 from hz _ hj h'];simp⟩
  obtain ⟨d,hd,hd',hd''⟩ := ht
  have hh : S.deficit w (S.row i) d ≥ 1 := by
    rw [S.deficit_eq];unfold sl at hd';unfold level at he;omega
  have hex : ∃ r, 0 < S.speed w (S.row i) r * S.sl r d := by
    by_contra! hn
    have he : S.deficit w (S.row i) d ≤ 0 := Finset.sum_nonpos (fun r _ => hn r)
    omega
  obtain ⟨r,hr⟩ := hex
  change 0 < S.speed w (S.row i) r * S.sl r d at hr
  have hr₁ := (S.sl_iff d).mp hd r
  have hr₂ : S.speed w (S.row i) r > 0 := pos_of_mul_pos_left hr hr₁
  have hr₃ : ¬T r := by intro h;rw [hd'' _ h,mul_zero] at hr;omega
  refine ⟨_,S.unit_site w r,?_,?_⟩
  · rw [S.sl_add];unfold speed at hr₂;change S.level i w - _ ≥ _;omega
  intro j hj hj'
  rw [S.sl_add,show S.sl j w = 0 from hz _ hj hj']
  by_cases h' : j=r
  · subst j;rw [S.coeff_unit (hz _ hj hj')];simp [hr₃]
  rw [S.coeff_zero (hz _ hj hj') h'];simp

end Oda.Concrete.Smooth

