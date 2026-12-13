import J31

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L


variable {v w : V} {j k : I}

theorem change_label (hi : S.level i v = 0) (hj : j ∈ T) :
    ∃ w : V, S.level i w = 0 ∧ S.level j w = 1 ∧ extra S i T w = extra S i T v := by
  classical
  obtain ⟨l,hl,hv,hv'⟩ := L.base hi
  by_cases e : j=l
  · subst l;exact ⟨v,hi,hv,rfl⟩
  have h₁ := (S.level_zero j v).mp (hv' j hj e)
  obtain ⟨w,m,hm,hw⟩ := S.edge_exists v j h₁
  have hi' := S.base_edge hi h₁ (by rintro rfl;exact L.omitRow hj) hw
  have he : S.level j w = m := by
    rw [level,hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,S.coeff_unit (hv' _ hj e),h₁]
    ring
  obtain ⟨a,_,ha,ha'⟩ := L.base hi'
  refine ⟨w,hi',?_,?_⟩
  · by_cases h : j=a
    · rw [h,ha]
    have := ha' _ hj h;omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨h₀,hn,h₃⟩ := extra_iff.mp hr
    exact extra_iff.mpr ⟨S.base_edge h₀ h₁ (by rintro rfl;contradiction) hw,hn,h₃⟩
  have := L.extra_count hi;have := L.extra_count hi';omega

omit [Fintype I] in
theorem fixed_label (hi : S.level i v = 0) (hi' : S.level i w = 0)
    (hj : j ∈ T) (hv : S.level j v = 1) (hw : S.level j w = 1) :
    ∀ k ∈ T, S.level k v = S.level k w := by
  have aux (u : V) (ha : S.level i u = 0) (hb : S.level j u = 1) (k) (hk : k ∈ T) (hne : k ≠ j) :
      S.level k u = 0 := by
    obtain ⟨l,_,_,he⟩ := L.base ha
    by_cases h : l=j
    · subst l;exact he _ hk hne
    have := he _ hj (Ne.symm h);omega
  intro k hk
  by_cases h : k=j
  · rw [h,hv,hw]
  exact (aux _ hi hv _ hk h).trans (aux _ hi' hw _ hk h).symm

end Label

end Oda.Concrete.Smooth

