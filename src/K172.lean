import K171

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem FlatTop.positive_ray (F:S.FlatTop v w i j h k g c d') (hz:S.Near z i j)
    (A:S.Tight z i j h m x) (hh:1≤S.sl h x) : S.Stroll i j h k x := by
  have hd:d'≤0 := by
    by_contra! he
    have := A.lower (F.swap.one he).swap
    omega
  have hc:1≤c := by
    by_contra! he
    linarith [F.depth hz,mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega)
      (show 0≤S.D z h by have := hz.high h;omega),
      mul_nonpos_of_nonpos_of_nonneg hd
      (show 0≤S.D z k by have := hz.high k;omega)]
  obtain ⟨hx,hy⟩:=A.fixed (F.one hc) hh
  exact F.swap.stroll_k hz A hy hx

end Oda.Concrete.Smooth

