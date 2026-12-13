import L13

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

theorem belt (hi:S.D z i=1) (hd:∀l,0≤S.D z l) (hn:¬Split V z) :
    S.climb j (fun e=>e=i) ∧ 3≤S.D z j := by
  have hc:S.climb j (fun e=>e=i):=by
    by_contra hc
    exact hn (M.coast_base hi rfl hd (fun _ _ _ N=>N.narrow hi hd hn hc)).split
  refine ⟨hc,?_⟩
  have hp:=M.flank_pos hi hd hn
  by_contra! hh
  rcases (show S.D z j=1 ∨ S.D z j=2 by omega) with h₁|h₂
  · exact hn (M.coast_one hi h₁ hd hc).split
  exact hn (M.coast_two hi h₂ hd hc (fun _ _ _ N=>N.rotate.swap.flank_pos hi hd hn)).split

end Board

theorem Flank.belt (H:S.Flank i j) (hi:S.D z i=1) (hd:∀l,0≤S.D z l) (hn:¬Split V z) :
    S.climb j (fun e=>e=i) ∧ 3≤S.D z j := by
  obtain ⟨he,v,hv,hw⟩:=H
  obtain ⟨h,k,M⟩:=board_of he hv hw
  exact M.belt hi hd hn

theorem Flank.shallow (H:S.Flank i j) (hi:S.D z i=1) (hd:∀l,0≤S.D z l)
    (hj:S.D z j≤2) : Split V z := by
  by_contra hn
  exact (H.belt hi hd hn).2.not_gt (by omega)


end Oda.Concrete.Smooth

