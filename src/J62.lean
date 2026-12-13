import J61

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Terrace
variable (N : S.Terrace i j t r)
include N

open scoped Pointwise

theorem bridge (hd : ∀ i, 3 ≤ S.D z i) {u s : ℤ}
    (U : S.Terrace i j u s) (hi : S.D z i=t+u) (hj : S.D z j=r+s) :
    ∃ p : R4, S.faceReal i j t r p ∧ S.faceReal i j u s (embed z-p) := by
  have hin : embed z ∈ convexHull ℝ (embed '' S.plank i j t r) +
      convexHull ℝ (embed '' S.plank i j u s) := by
    apply separate (S.plank_fin i j t r) (S.plank_fin i j u s)
    intro f
    obtain ⟨v,h,k,M,hh,hk⟩ := N.fan f
    exact M.bound_sum hd N U hi hj f hh hk
  obtain ⟨p,hp,q,hq,he⟩ := hin
  exact ⟨p,S.face_hull i j t r hp,S.face_hull i j u s (by rwa [← he,add_sub_cancel_left])⟩

theorem get_plane : ∃ P : Pad, P.axis=Board.axis S i j ∧ S.sl i P.a=t ∧ S.sl j P.a=r := by
  obtain ⟨v,h,k,M,_⟩ := N.fan 0
  obtain ⟨x,hx,_⟩ := N.rich _ _ _ M
  obtain ⟨P,he,ha⟩ := M.plane x
  exact ⟨P,he,by rw [ha];exact hx.2.1,by rw [ha];exact hx.2.2⟩

end Terrace

end Oda.Concrete.Smooth

