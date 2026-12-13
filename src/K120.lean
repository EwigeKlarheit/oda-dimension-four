import K119

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Awning
variable {H:ℤ} (R:S.Awning v w i j h k g H n c d')
include R
omit [Fintype I] in
theorem swap : S.Awning v w i j k h g H n d' c :=
  ⟨R.base.swap,R.north.swap,R.pos,R.tall,fun x=>by rw [R.high];ring⟩

omit [Fintype I] in
theorem depth (hz:S.Near z i j) : 6+n≤3*H+c*S.D z h+d'*S.D z k := by
  have hu := R.high (z-0)
  simp only [sl_sub] at hu
  rw [hz.wi,hz.wj] at hu
  linarith only [hu,hz.high g,R.high 0]

omit [Fintype I] in
theorem coeff (hz:S.Near z i j) : 3≤H+c ∨ 3≤H+d' := by
  by_contra! he
  have := R.tall
  have := R.pos
  linarith [R.depth hz,
    mul_le_mul_of_nonpos_left (hz.high h) (show c≤0 by omega),
    mul_le_mul_of_nonpos_left (hz.high k) (show d'≤0 by omega)]

theorem middle : S.Pos i j h k 1 2 0 0 := by
  obtain ⟨x,hx,hi,hg,hh,hk⟩ := R.north.unit
  have he := R.high x;rw [hg,hi,hh,hk,mul_one,mul_zero,mul_zero] at he
  exact R.base.along_j R.base.unit ⟨x,hx,hi,rfl,hh,hk⟩ (by omega)
    (by have := R.tall;omega)

theorem lift : 0≤n+c := by
  obtain ⟨x,hx,hh,hg,hi,hk⟩ := R.north.diagonal.unit
  have he := R.high x;rw [hg,hi,hh,hk,mul_zero,mul_one,mul_zero] at he
  have := (S.sl_iff _).mp hx j;omega
end Awning

end Oda.Concrete.Smooth

