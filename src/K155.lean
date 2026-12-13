import K154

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
theorem tangent (J:S.Jam z i j h k H b c d') (P:S.Pos i j h k 1 2 t s) :
    0≤s-1+c*t ∧ 0≤H+n+b-1+(a-b*c)*t+b*(s-1+c*t) := by
  have hq : 0≤s-1+c*t := by
    rcases R.small_slope J with e|e
    · have := R.qbound e.le P;rw [e,zero_mul];omega
    have := R.top.lower P;rw [e,one_mul] at this;omega
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=P
  have := (S.sl_iff _).mp hx l
  rw [R.side,hi,hj,hh,hk] at this
  exact ⟨hq,by linarith⟩

theorem narrow (hz:S.Near z i j) (J:S.Jam z i j h k H b c d') (ha:H+n+b-1+a-b*c≤0) :
    H+n+b=1 ∧ a=0 ∧ b=0 := by
  obtain ⟨h₁,h₂,h₃⟩:=R.pressure hz J
  have he : H+n+b=1 := by
    by_contra! h'
    have h₄ : 0<H+n+b-1 := by omega
    have aux (t s:ℤ) (P:S.Pos i j h k 1 2 t s) : t+(s-1+c*t)≤1 := by
      obtain ⟨hw,hu⟩:=R.tangent J P
      by_contra! h₅
      have := mul_nonpos_of_nonpos_of_nonneg ha P.nn.2.2.1
      have := mul_nonpos_of_nonpos_of_nonneg (show H+n+b-1+b≤0 by omega) hw
      linarith [mul_pos h₄ (sub_pos.mpr h₅)]
    rcases J.either with ⟨_,⟨t,s,P,hp⟩,_⟩|⟨hc,t,s,P,hq⟩
    · have := hz.high h;have := (R.tangent J P).1;have := aux t s P;omega
    have := hz.high k;have := P.nn
    have H' := aux t s P;rw [hc,zero_mul] at H';omega
  have hb : b=0 := by
    obtain ⟨t,s,P,hq⟩:=J.qq (R.small_slope J)
    have hu := (R.tangent J P).2
    by_contra! h'
    have := mul_nonpos_of_nonpos_of_nonneg (show a-b*c≤0 by omega) P.nn.2.2.1
    have := mul_neg_of_neg_of_pos (show b<0 by omega) (show 0<s-1+c*t by omega)
    omega
  obtain ⟨t,s,P,hp⟩:=J.pp
  have hu := (R.tangent J P).2
  rw [hb,zero_mul] at ha
  rw [hb,zero_mul,zero_mul,sub_zero] at hu
  have hh : 0≤a := nonneg_of_mul_nonneg_left (show 0≤a*t by omega) (by omega)
  exact ⟨he,by omega,hb⟩
end Shelf

end Oda.Concrete.Smooth

