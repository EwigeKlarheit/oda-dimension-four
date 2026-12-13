import K116

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf
variable {H:ℤ} (R:S.Shelf v y₁ w i j h k g l H n a b c d')
include R
theorem solo (hz:S.Near z i j) (hc:1≤c) (hd:1≤d') (hb:H+b≤1) : S.SumHit j i h k := by
  obtain ⟨he,h₀,h₁⟩ := R.loss hd hb
  have hp := R.height
  have hm : b= -(H-1) := by omega
  have ma : (H-1)*(S.D z k-2)+4-n≤a*S.D z h := by
    have hU := R.side (z-0)
    simp only [sl_sub] at hU
    rw [hz.wi,hz.wj,hm] at hU
    have hf := R.side 0
    rw [hm] at hf
    linarith only [hU,hf,hz.high l]
  have ha : 1≤a := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg (show a≤0 by omega)
      (show 0≤S.D z h by have := hz.high h;omega)
    have := mul_nonneg (show 0≤H-1 by omega)
      (show 0≤S.D z k-2 by have := hz.high k;omega)
    omega
  have P:S.Pier z v w i j h k g l 0 n a (H-1) c d' :=
    ⟨hz,R.top.base,R.edge,fun h=>R.rim h,
      fun x=>by rw [R.top.plane];ring,fun x=>by rw [R.side,hm];ring,
      le_rfl,ha,hc,hd,by omega,by rw [zero_mul];omega,
      by omega,.inr rfl,fun h=>by by_contra! hg;have := R.low he (by omega);omega⟩
  exact P.close
end Shelf

end Oda.Concrete.Smooth

