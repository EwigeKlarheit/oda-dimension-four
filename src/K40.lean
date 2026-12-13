import K39

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem padded (hz : S.Near z i j) (f : R4 →ₗ[ℝ] ℝ)
    (hh : f (embed (S.step v h)) ≤ 0) (hk : f (embed (S.step v k)) ≤ 0) :
    ∃ x ∈ S.plank i j 1 2, ∃ y ∈ S.plank i j 2 1,
      2 * f (embed z) - f (embed (S.step v h)) - f (embed (S.step v k)) ≤
        2 * (f (embed x) + f (embed y)) := by
  obtain ⟨a,b,c,d',⟨x,hx,hx₁,hx₂,hx₃,hx₄⟩,⟨y,hy,hy₁,hy₂,hy₃,hy₄⟩,hc⟩ :=
    M.clearance hz _ _ (neg_nonneg.mpr hh) (neg_nonneg.mpr hk)
  have he (l) : (bank S l).r (embed (z-y)) = ((S.D z l - S.sl l y:ℤ):ℝ) := by
    rw [Row.at_int,bank_int,← S.sl_sub];rfl
  have hv := M.objective f (x:=x) (p:=embed (z-y))
    (by rw [he,hz.wi,hx₁,hy₁];norm_num) (by rw [he,hz.wj,hx₂,hy₂];norm_num)
  rw [he,he,hx₃,hx₄,hy₃,hy₄,map_sub,map_sub,Int.cast_sub,Int.cast_sub] at hv
  exact ⟨x,⟨hx,hx₁,hx₂⟩,y,⟨hy,hy₁,hy₂⟩,by linarith only [hv,hc]⟩

theorem support_sum (hz : S.Near z i j) (f : R4 →ₗ[ℝ] ℝ) :
    ∃ x ∈ S.plank i j 1 2, ∃ y ∈ S.plank i j 2 1, f (embed z) ≤ f (embed x) + f (embed y)
      ∧ (f (embed z) = f (embed x) + f (embed y) → ∀ u ∈ axis S i j, f u=0) := by
  obtain ⟨v,h,k,N,hh,hk⟩ := M.summit f
  obtain ⟨x,hx,y,hy,hp⟩ := N.padded hz f hh hk
  refine ⟨x,hx,y,hy,by linarith,?_⟩
  intro he u hu
  rw [N.eval hu f,show f (embed (S.step v h))=0 by linarith,
    show f (embed (S.step v k))=0 by linarith];ring

open scoped Pointwise

theorem inside_sum (hz : S.Near z i j) :
    embed z ∈ convexHull ℝ (embed '' S.plank i j 1 2) +
      convexHull ℝ (embed '' S.plank i j 2 1) := by
  apply separate (S.plank_fin i j 1 2) (S.plank_fin i j 2 1)
  intro f
  obtain ⟨x,hx,y,hy,h,_⟩ := M.support_sum hz f
  exact ⟨x,hx,y,hy,h⟩

end Board

end Oda.Concrete.Smooth

