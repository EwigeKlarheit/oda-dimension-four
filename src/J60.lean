import J59

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
omit [Fintype I] in
theorem face_hull (S : Smooth V I) (i j : I) (t r : ℤ) {p : R4}
    (hp : p ∈ convexHull ℝ (embed '' S.plank i j t r)) : S.faceReal i j t r p := by
  have hc : Convex ℝ {q | S.faceReal i j t r q} := by
    intro x hx y hy a b ha hb hab
    have hw (R : Row) : R.r (a • x + b • y) = a * R.r x + b * R.r y := by
      simp only [Row.r,map_add,map_smul,smul_eq_mul]
      linear_combination -(R.c:ℝ) * hab
    refine ⟨?_,?_,fun k => ?_⟩
    · rw [hw,hx.1,hy.1,← add_mul,hab,one_mul]
    · rw [hw,hx.2.1,hy.2.1,← add_mul,hab,one_mul]
    rw [hw];exact add_nonneg (mul_nonneg ha (hx.2.2 k)) (mul_nonneg hb (hy.2.2 k))
  refine convexHull_min ?_ hc hp
  rintro _ ⟨y,hy,rfl⟩; exact plank_real hy

omit [Fintype I] in
theorem face_mix {p q : R4} {r' : ℤ} (ha : S.faceReal i j t r p)
    (hb : S.faceReal i j t r' q) {s : ℤ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : (1-u)*r + u*r' = (s:ℝ)) :
    S.faceReal i j t s (p + u • (q-p)) := by
  refine ⟨?_,?_,fun a => ?_⟩
  · rw [Row.interpolate,ha.1,hb.1];ring
  · rw [Row.interpolate,ha.2.1,hb.2.1,he]
  rw [Row.interpolate]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (ha.2.2 _)) (mul_nonneg hu (hb.2.2 _))

end Oda.Concrete.Smooth

