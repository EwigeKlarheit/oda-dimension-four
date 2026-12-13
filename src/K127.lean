import K126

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

theorem stroll_zero (hz:S.Near z i j) (A:S.Tight z i j h m x)
    (hh:S.sl h x=0) (hk:S.sl k x=0) : S.Stroll i j h k x := by
  obtain ⟨w,g,H,n,c,d',R⟩ := M.awning ⟨x,A.real.1,A.real.2.1,A.real.2.2,hh,hk⟩
  apply A.step (R.good_unit hz A hk) (by omega)
  intro p q P _
  rw [hk,sub_self,mul_zero,sub_zero]
  exact P.nn.2.2.2

end Board

end Oda.Concrete.Smooth

