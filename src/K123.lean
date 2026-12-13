import K122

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
theorem falling (hz:S.Near z i j) (hd:H+d'≤1) : 1≤c := by
  by_contra! he
  have := R.tall;have := R.pos
  linarith [R.depth hz,
    mul_le_mul_of_nonpos_left (hz.high h) (show c≤0 by omega),
    mul_le_mul_of_nonpos_left (hz.high k) (show d'≤0 by omega)]

omit [Fintype I] in
theorem on_y (Q:S.Pos i j h k 2 1 a b) : 1≤2*H-n+c*a+d'*b := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := Q
  have := (S.sl_iff _).mp hx g
  rw [R.high,hi,hj,hh,hk] at this;omega

theorem lost_right (hz:S.Near z i j) (A:S.Tight z i j h m x) (W:S.Spring i k l h b)
    (hd:H+c≤1) : False := by
  have hb := W.cost hz.high
  have := hz.high i;have := hz.high k;have := hz.high h
  have hb' : 1≤b := by
    have := pos_of_mul_pos_left (show 0<b*S.D z h by omega) (show 0≤S.D z h by omega)
    omega
  have hm : m≤1 := A.low_y (R.swap.transposed W hb').swap
  have hs : 1≤d' := R.swap.falling hz hd
  obtain ⟨u,y,Q,P,hu⟩ := R.base.reach_min A
  have ht : 0≤1-2-y+b*m := by
    obtain ⟨d,hd,hi,_,hh,hk⟩ := P
    have := (S.sl_iff _).mp hd l
    rw [W.plane,hi,hk,hh] at this;exact this
  have hm' : m=1 := by
    by_contra! hn
    have := P.nn.2.2.2
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤b by omega) (show m≤0 by omega)
    omega
  have hU := Q.nn.2.2.2
  rw [hm',mul_one] at ht
  have he := R.on_y Q
  rw [hm',mul_one] at he
  have h₁ := mul_le_mul_of_nonneg_left (show u≤b-2 by omega) (show 0≤d' by omega)
  have h₂ : 2≤H+d'*(b-1)+c := by
    have := R.lift
    have h₀ := mul_nonneg (show 0≤d' by omega) (show 0≤b-2 by omega)
    linarith
  have h₃ : 2≤H+d'*b+c := by linarith
  have P₁ := (R.swap.band W (t:=b-1) (by omega) (by omega) h₂).swap
  have P₂ := (R.swap.band W (t:=b) (by omega) le_rfl h₃).swap
  exact A.excl P₁ P₂ (by omega) (by omega)
end Awning

end Oda.Concrete.Smooth

