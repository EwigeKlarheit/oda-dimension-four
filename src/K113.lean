import K112

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem corner_sum (S:Smooth V I) (z:L4) : S.LevelCorner z := by
  intro v w i j h k g l r a c d' hz B ha hc hd hm
  obtain ⟨u,U,_⟩ := B.bottom
  have P:S.Pier z v u i j h k g l r 0 a 0 c d' :=
    ⟨hz,B.base,U,fun he=>B.brim he,B.high,fun x=>by rw [B.side];ring,
      B.rate,ha,hc,hd,hm,B.coeff.2,by omega,.inl rfl,by omega⟩
  exact P.close

end Oda.Concrete.Smooth

