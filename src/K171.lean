import K170

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k 2 c d')
include T
theorem diagonal_ray (hz:S.Near z i j) (A:S.Tight z i j h m x)
    (hh:1≤S.sl h x) : S.Stroll i j h k x := by
  have hd:d'≤0 := by
    by_contra! he
    have := A.lower (T.swap.both_unit he (t:=1) (s:=2) le_rfl (by decide) (by decide)).swap
    omega
  have hc:1≤c := by
    by_contra! he
    have hu:=T.depth z
    rw [hz.wi,hz.wj] at hu
    linarith [hz.high g,mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega)
      (show 0≤S.D z h by have := hz.high h;omega),
      mul_nonpos_of_nonpos_of_nonneg hd
      (show 0≤S.D z k by have := hz.high k;omega)]
  obtain ⟨hx,hy⟩:=A.fixed (T.both_unit hc (t:=1) (s:=2) le_rfl (by decide) (by decide)) hh
  exact T.unit_ray hz (by decide) (T.common hz).1 A hx hy
end Triangle

end Oda.Concrete.Smooth

