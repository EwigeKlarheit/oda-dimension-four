import K145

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
theorem slope : -1≤c := by
  obtain ⟨y,hy,hh,hy',_,hk⟩ := R.top.north.diagonal.unit
  rw [R.top.plane,hh,hk,mul_one,mul_zero] at hy'
  have := (S.sl_iff _).mp hy j;omega

omit [Fintype I] in
theorem floor (Q:S.Pos i j h k 2 1 t s) : 0≤c*t+d'*s ∧ 2≤H+a*t+b*s := by
  obtain ⟨y,hy,hi,hj,hh,hk⟩:=Q
  have hp:=(S.sl_iff _).mp hy g
  rw [R.top.plane,hj,hh,hk] at hp
  have hu:=(S.sl_iff _).mp hy l
  rw [R.side,hi,hj,hh,hk,sub_self,mul_zero] at hu
  omega

theorem top_one (A:S.Tight z i j h m x) (hx:S.sl h x=0) :
    S.sl k x=1 ∧ 1≤d' := by
  have he := R.top.lower (A.on_grid hx k)
  rw [mul_zero] at he
  have hd:=pos_of_mul_pos_left (show 0<d'*S.sl k x by omega) ((S.sl_iff _).mp A.real.1 k)
  exact ⟨(A.fixed (R.top.swap.one hd).swap hx.ge).2,hd⟩

omit [Fintype I] in
theorem qbound (hc:c≤0) (P:S.Pos i j h k 1 2 t s) : 1≤s := by
  have hp:=P.nn
  have :=R.top.lower P
  by_contra! hs
  rw [show s=0 by omega,mul_zero] at this
  have := mul_nonpos_of_nonpos_of_nonneg hc hp.2.2.1
  omega
end Shelf

end Oda.Concrete.Smooth

