import K67

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def spread (S : Smooth V I) (i : I) := Finset.univ.image (S.warp i)

omit [Fintype I] in
theorem spread_mem (S : Smooth V I) (i : I) (v : V) : S.warp i v ∈ S.spread i :=
  Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

omit L in
theorem improve (S : Smooth V I) (i : I) (f : R4 →ₗ[ℝ] ℝ) (v : V) :
    ∃ w : V, f (embed v.val) ≤ f (embed (S.warp i w)) := by
  by_cases hv : S.level i v=0
  · rcases le_total (f (embed (S.step v i))) 0 with h|h
    · exact ⟨v,by rw [warp,map_sub,map_sub];linarith only [h]⟩
    have hv' := (S.level_zero _ _).mp hv
    obtain ⟨w,m,hm,hw⟩ := S.edge_exists v i hv'
    have hw' : S.level i w ≠ 0 := by
      rw [level,hw,map_add,map_zsmul,S.coeff_unit hv,zsmul_eq_mul,Int.cast_id,hv'];omega
    refine ⟨w,?_⟩
    rw [warp_eq hw',hw,map_add,map_zsmul,map_add,map_zsmul,zsmul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast (show (0:ℤ)≤m by omega)) h)
  exact ⟨v,by rw [warp_eq hv]⟩

omit L in
theorem old_in (i:I) (S : Smooth V I) (p : R4) (hp : p∈hull V) : p∈hull (S.spread i) := by
  by_contra hn
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (((S.spread i).finite_toSet.image embed4).isCompact_convexHull ℝ).isClosed hn
  have hs : hull V ⊆ {p|f p≤u} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := improve S i f.toLinearMap ⟨x,hx⟩
    exact hw.trans (hu _ (vertex (V:=S.spread i) ⟨S.warp i w,spread_mem S i w⟩)).le
  exact hf.not_ge (hs hp)

theorem spread_hull (R : S.Fresh i T) (p : R4) :
    p ∈ hull (S.spread i) ↔ ∀ j, j≠i → 0≤(bank S j).r p := by
  constructor
  · intro hp j hj
    rw [bank_real,sub_nonneg]
    refine convexHull_min ?_ (convex_halfSpace_le (S.normal j).isLinear _) hp
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    change S.normal j (embed _)≤_
    rw [normal,extend_at]
    exact_mod_cast (sub_nonneg.mp (L.fresh R v hj).1)
  intro hp
  have hv (v : V) : embed v.val ∈ hull (S.spread i) := old_in i S _ (vertex v)
  rcases le_total 0 ((bank S i).r p) with hi|hi
  · exact old_in i S p ((bank_hull _).mp (fun j => by
      by_cases he : j=i
      · rwa [he]
      exact hp j he))
  by_contra hn
  obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (((S.spread i).finite_toSet.image embed4).isCompact_convexHull ℝ).isClosed hn
  obtain ⟨v,he|he⟩ := L.support_near f.toLinearMap hp hi
  · exact hf.not_ge (he.trans (hu _ (hv v)).le)
  exact hf.not_ge (he.trans (hu _ (vertex (V:=S.spread i) ⟨S.warp i v,spread_mem S i v⟩)).le)

end Collar

end Oda.Concrete.Smooth

