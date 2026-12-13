import Rays

/-! Unit-adjoint geometry, dimension four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Frame
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {S : Smooth V I} {x : R4} (B : S.Frame x)

namespace Bad
variable [Fintype I] {B} (C : B.Bad)
include C

theorem inward (hx : S.adj x) (i : Fin 4) : S.adj (x - B.d i) := by
  have hn : -B.d i ≠ 0 := by
    rw [neg_ne_zero]
    intro h
    have := B.dual i i
    simp [h] at this
  have hm (r) (hr : S.tight x r) : S.normal r (-B.d i) ≤ 0 := by
    obtain ⟨k,rfl⟩ := C.only hx r hr
    rw [map_neg,B.dual]
    split <;> norm_num
  obtain ⟨t,j,ht,hy,hj,hj'⟩ := S.ray hx hn hm
  let y := x+t • (-B.d i)
  have hk (k) (h : k ≠ i) : S.tight y (B.b k) := by
    unfold Smooth.tight y
    rw [map_add,map_smul,map_neg,B.dual,
      if_neg h,neg_zero,smul_zero,add_zero]
    exact B.tight k
  have hcy : S.corner y := by
    intro w hw
    have ho (k) (h : k ≠ i) : S.normal (B.b k) w = 0 := hw _ (hk k h)
    apply B.sep
    intro k
    by_cases h : k=i
    · subst k
      have h₀ := hw j hj'
      rw [map_neg] at hj
      rw [B.expand _ w,Finset.sum_eq_single i] at h₀
      · exact (mul_eq_zero.mp h₀).resolve_left (neg_pos.mp hj).ne
      · intro l _ hli;rw [ho l hli,mul_zero]
      simp
    exact ho k h
  obtain ⟨v,hv⟩ := C.twice
  obtain ⟨w,hw⟩ := half_lattice hy hcy
  have he : (S.row C.e (v-w):ℝ) = t := by
    rw [← extend_at,map_sub,hv,hw]
    change S.normal C.e (_-_) = t
    rw [map_sub,map_smul,map_smul,map_add,map_smul,map_neg,C.value]
    simp only [smul_eq_mul]
    ring
  have h₁ : 1 ≤ t := by
    have h₀ : 0 < S.row C.e (v-w) := by
      exact_mod_cast he.symm ▸ ht
    rw [←he]
    exact_mod_cast (show 1 ≤ S.row C.e (v-w) by omega)
  intro r
  have hr := hy r
  rw [map_add,map_smul,map_neg,smul_eq_mul] at hr
  rw [map_sub]
  by_cases h : 0 ≤ S.normal r (B.d i)
  · exact (sub_le_self _ h).trans (hx r)
  nlinarith

theorem inner_site (hx : S.adj x) (i : Fin 4) : Site V 1 (C.inner i) := by
  apply one_site.mpr
  apply (S.exact_hull _).mpr
  intro r
  change S.normal r (embed (C.inner i)) ≤ (S.height r:ℝ)
  rw [C.inner_value]
  exact (C.inward hx i r).trans (sub_le_self _ zero_le_one)

theorem pair (hx : S.adj x) {a b : I} (ha : S.tight x a) (hb : S.tight x b) :
    x ∈ convexHull ℝ (embed '' S.slice2 a b) := by
  obtain ⟨j,rfl⟩ := C.only hx a ha
  obtain ⟨k,rfl⟩ := C.only hx b hb
  have hi : ∃ i : Fin 4, j ≠ i ∧ k ≠ i := by
    by_contra! h
    have := h 0; have := h 1; have := h 2
    omega
  obtain ⟨i,hji,hki⟩ := hi
  have h₁ : C.outer i ∈ S.slice2 (B.b j) (B.b k) := by
    exact ⟨C.good_outer i,by rw [C.outer_value,map_add,B.dual,if_neg hji,add_zero];exact ha,
      by rw [C.outer_value,map_add,B.dual,if_neg hki,add_zero];exact hb⟩
  have h₂ : C.inner i ∈ S.slice2 (B.b j) (B.b k) := by
    exact ⟨C.inner_site hx i,by rw [C.inner_value,map_sub,B.dual,if_neg hji,sub_zero];exact ha,
      by rw [C.inner_value,map_sub,B.dual,if_neg hki,sub_zero];exact hb⟩
  apply chord (w := B.d i) (s := 1) (t := 1) zero_lt_one zero_lt_one (convex_convexHull ℝ _)
  · rw [one_smul]
    exact subset_convexHull ℝ _ ⟨_,h₁,C.outer_value i⟩
  rw [one_smul,←sub_eq_add_neg]
  exact subset_convexHull ℝ _ ⟨_,h₂,C.inner_value i⟩

end Bad
end Oda.Concrete.Smooth.Frame
