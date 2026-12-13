import J85

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M

theorem either_lift (hd : ∀ d, 3 ≤ S.D z d) (hi : S.D z i=4) (hj : S.D z j=3)
    (hn : ¬Split V z) :
    S.climb i (fun a => a=j ∨ a=k) ∨ S.climb i (fun a => a=j ∨ a=h) := by
  by_contra! hnot
  obtain ⟨w,a,N,hw,_,ha⟩ := M.stopped hnot.1
  apply hn
  refine stop_split hd hi hj M.ij hw N.ik.symm ha ?_
  intro c hc
  by_contra! hu
  have hc' : S.level c w=0 := by
    apply (S.level_zero _ _).mpr
    by_contra hh
    simp [speed,step,hh] at hu
  have ht : 2 ≤ S.sl i (w.val+S.step w c) := by
    rw [S.sl_add,show S.sl i w=1 from hw]
    unfold speed at hu;omega
  have hz := S.first_kept N.i0 hc.symm
  rcases N.all_rows hc' with e|e|e|e
  · exact hc e
  · subst c
    exact hnot.1 ⟨_,S.unit_site w h,ht,by
      rintro u (rfl|rfl);exact hz;exact S.first_kept N.h0 N.jh.symm⟩
  · subst c
    exact hnot.2 ⟨_,S.unit_site w k,ht,by
      rintro u (rfl|rfl);exact hz;exact S.first_kept N.j0 N.jh⟩
  subst c;omega
end Board

end Oda.Concrete.Smooth

