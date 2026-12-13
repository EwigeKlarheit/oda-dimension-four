import K147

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
theorem jam_k (hz:S.Near z i j) (A:S.Tight z i j k m x) (hh:S.sl h x=0)
    (hk:S.sl k x=1) (hs:¬S.Stroll i j k h x) : S.Jam z i j h k H b c d' := by
  have hm : m=0 := (A.low_y R.top.edge.swap).antisymm A.min_pos
  subst m
  obtain ⟨u,q,P,Q,hu⟩:=R.top.base.swap.reach_min A
  have hc : c=0 := by
    have ha := (R.floor Q.swap).1
    rw [mul_zero] at ha
    have hb := nonneg_of_mul_nonneg_left (show 0≤c*q by omega)
      (show 0<q by have :=P.nn;omega)
    by_contra! h'
    have := A.lower (R.top.one (by omega)).swap
    omega
  have hp:S.Pos i j h k 1 2 0 1:=⟨x,A.real.1,A.real.2.1,A.real.2.2,hh,hk⟩
  have hd:=R.top.lower hp
  rw [mul_zero,mul_one] at hd
  obtain ⟨y,hy,he⟩ := R.top.base.swap.crossing A
  have hq := pos_of_plank h k hy
  have hd' := hz.high k
  refine ⟨.inr hc,by omega,hp,?_,?_,by omega,?_,?_,.inr ⟨hc,_,_,hq,by omega⟩⟩
  · intro U;apply hs (A.step U.swap (by omega) ?_)
    intro p q P _;rw [hh,sub_self,mul_zero]
    have := P.nn;omega
  · intro _ U;have := (A.fixed U.swap hk.ge).2;omega
  · by_contra! h'
    apply R.top.base.swap.tilt_forced A 0
    intro y hy
    have P:=pos_of_plank h k hy
    have := h' _ _ P;have := P.nn;rw [mul_zero];omega
  exact fun _=>⟨_,_,hq,by rw [hc,zero_mul];omega⟩
end Shelf

end Oda.Concrete.Smooth

