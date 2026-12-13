import K156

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
theorem at_x (J:S.Jam z i j h k H b c d') (hd:d'=1) {f:I} {e r:ℤ} (hH:5≤H)
    (hn:n=1-H) (ha:a=0) (hb:b=0)
    (Y:S.Board y₂ f g h l)
    (plane:∀x:L4, S.sl f x=1-(1+c)*S.sl h x-S.sl k x+e*S.sl g x+r*S.sl l x) :
    False := by
  obtain ⟨x,hx,hg,hf,hh,hl⟩:=Y.switch.unit
  rw [plane,hh,hg,hl] at hf
  rw [R.top.plane,hh,hd] at hg
  rw [R.side,hn,ha,hb,show S.sl j x-1=e by linarith] at hl
  have hi := (S.sl_iff _).mp hx i
  have he:e≤1 := by
    by_contra! he'
    linarith [mul_nonneg (show 0≤H-1 by omega) (show 0≤e-2 by omega)]
  obtain ⟨p,q,⟨x,hx,hi,hj,hh,hk⟩,hp⟩:=J.pp
  have hl : S.sl l x=0 := by rw [R.side,hi,hj,hn,ha,hb];ring
  have hG := (S.sl_iff _).mp hx g
  have hF := (S.sl_iff _).mp hx f
  rw [plane,hl] at hF
  have ht:=R.top.plane x
  rw [hd,hj] at ht
  linarith [mul_nonpos_of_nonpos_of_nonneg (show e-1≤0 by omega) hG]
end Shelf

end Oda.Concrete.Smooth

