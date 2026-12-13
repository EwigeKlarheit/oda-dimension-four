import L42

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem real_sl (l:I) (p:R4) :
    S.val p l = (S.level l v:ℝ) + S.speed v (S.row l) i*S.val p i +
        S.speed v (S.row l) j*S.val p j + S.speed v (S.row l) h*S.val p h +
        S.speed v (S.row l) k*S.val p k := by
  classical
  have he:=Collar.chart_eval S p v (S.normal l)
  have hf : ∑ r,(bank S r).r p * S.normal l (embed (S.step v r)) =
      ∑ r ∈ ({i,j,h,k}:Finset I), (bank S r).r p * S.normal l (embed (S.step v r)) :=by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro r _ hr
    have hs:S.row r v≠S.height r:=fun e=>hr
      (by simpa only [Finset.mem_insert,Finset.mem_singleton] using M.all_rows ((S.level_zero _ _).mpr e))
    simp [step,hs]
  rw [hf] at he
  simp [M.ij,M.ih,M.ik,M.jh,M.jk,M.hk,bank_real,normal,extend_at] at he
  unfold val speed level normal;push_cast;linarith only [he]

theorem slack_four (l:I) (p:R4) :
    S.pack p l = 2*(S.level l v:ℝ) + S.speed v (S.row l) i*S.pack p i +
        S.speed v (S.row l) j*S.pack p j + S.speed v (S.row l) h*S.pack p h +
        S.speed v (S.row l) k*S.pack p k :=by
  have he:=M.real_sl l p
  have hf:=M.real_sl l 0
  simp only [val,map_zero,sub_zero] at he hf
  unfold pack
  linarith only [he,hf]

end Board

end Oda.Concrete.Smooth

