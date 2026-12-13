import K146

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
theorem jam_h (hz:S.Near z i j) (A:S.Tight z i j h m x) (hh:S.sl h x=0)
    (hs:¬S.Stroll i j h k x) : S.Jam z i j h k H b c d' := by
  obtain ⟨hk,hd⟩ := R.top_one A hh
  have hc : c≤0 := by
    by_contra! h'
    apply hs (A.exposed hh hk (R.top.one h') ?_)
    intro p q P
    have HB := R.top.lower P
    have := P.nn
    by_contra! h
    rw [show p=0 by omega,show q=0 by omega,mul_zero,mul_zero] at HB
    omega
  have hm : m=0 := (A.low_y R.top.edge).antisymm A.min_pos
  subst m
  obtain ⟨u,q,P,Q,hu⟩:=R.top.base.reach_min A
  have hb := (R.floor (R.top.base.swap.along_h R.top.edge.swap Q.swap
    (a:=1) (by decide) (by have := P.nn;omega)).swap).2
  rw [mul_zero,mul_one] at hb
  obtain ⟨y,hy,he⟩ := R.top.base.crossing A
  have hp := pos_of_plank h k hy
  have hd' := hz.high h
  refine ⟨by have := R.slope;omega,hd,(R.top.swap.one hd).swap,?_,?_,?_,⟨_,_,hp,by omega⟩,
    ?_,.inl ⟨by omega,⟨_,_,hp,by omega⟩,?_⟩⟩
  · intro U;have := (A.fixed U hh.ge).2;omega
  · intro _ U;apply hs (A.exposed hh hk U ?_)
    intro p q' U;have := R.qbound hc U;omega
  · intro e f U;apply hs (A.exposed hh hk U ?_)
    intro p q' U;have := R.top.lower U;rw [e,f,one_mul,neg_one_mul] at this;omega
  · intro h'
    by_contra! F
    apply R.top.base.tilt_forced A (-c)
    intro u hu
    have P:=pos_of_plank h k hu
    have hx := F _ _ P
    rw [hh,hk,sub_zero,mul_neg,mul_comm (S.sl h u)]
    rcases h' with e|e
    · have := R.qbound hc P;rw [e,zero_mul] at hx ⊢;omega
    have hb:=R.top.lower P;rw [e,one_mul] at hb;omega
  rintro q ⟨P,Q⟩;exact A.excl P Q (by omega) (by omega)
end Shelf

end Oda.Concrete.Smooth

