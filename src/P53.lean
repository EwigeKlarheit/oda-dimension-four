import P52

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

namespace Shore
variable (D : Turn (S.deck i t) H P Q w F) (L : Shore S i j h k v w F)
include L

omit [Fintype I] in
theorem swap : Shore S i j k h v w F := ⟨L.1.swap,L.2.1,L.2.2.2,L.2.2.1⟩

theorem eval (R : L4 →+ ℤ) (eq : S.sl i x=S.sl i w) :
    count R w x = S.sl j x * R (S.step v j) + S.sl h x * R (S.step v h)
      + S.sl k x * R (S.step v k) := by
  have a := L.1.toBoard.loss R x
  have b := L.1.toBoard.loss R w
  rw [L.2.1,L.2.2.1,L.2.2.2] at b
  rw [eq] at a
  unfold speed at a b
  unfold count
  linear_combination b - a

include D
theorem flat (ht : t=0 ∨ t=1) : F (S.step v h)=0 := by
  by_contra ne
  have hh := L.1.flat.lt_of_ne ne
  have lead {x:L4} (R : L4 →+ ℤ) (hx : x∈S.deck i t) (he : F x=F w) :
      count R w x = S.sl k x * R (S.step v k) := by
    have mx : Summit (S.deck i t) F x :=
      ⟨hx,fun y hy=>(D.2.1.2 y hy).trans_eq he.symm⟩
    obtain ⟨a,b⟩ := L.1.flats ht mx
    rw [L.eval R (hx.2.trans D.2.1.1.2.symm),a,b hh,zero_mul,zero_mul,zero_add,zero_add]
  have pos {x:L4} (hx : x∈S.deck i t) (he : F x=F w) (hp : H w<H x) : 0<S.sl k x :=
    lt_of_le_of_ne ((S.sl_iff _).mp hx.1 k) (by
      intro e
      have h := lead H hx he
      rw [←e,zero_mul] at h
      exact hp.ne (sub_eq_zero.mp h).symm)
  obtain ⟨a,ha,ha',ea,pa⟩ := D.2.2.1
  obtain ⟨b,hb,hb',eb,pb⟩ := D.2.2.2.1
  obtain ⟨u,hu,hu',eu,pu⟩ := D.2.2.2.2
  have neg : P (S.step v k)≤0 := by
    by_contra! h
    exact pa.not_gt (sub_pos.mp ((lead P ha ea).symm ▸
      (mul_pos (pos ha ea ha') h) : 0<count P w a))
  have pos' : 0≤P (S.step v k) := by
    by_contra! h
    have g := mul_neg_of_pos_of_neg (pos hb eb hb') h
    rw [←lead P hb eb] at g
    exact pb.not_gt (sub_neg.mp g)
  have e := lead P hu eu
  rw [le_antisymm neg pos',mul_zero] at e
  exact pu (sub_eq_zero.mp e)

theorem height (ht : t=0 ∨ t=1) (hx : S.sl i x=t) :
    F x-F w = S.sl j x*F (S.step v j) := by
  rw [L.1.pitch F x,L.1.pitch F w,hx,D.2.1.1.2,L.flat D ht,L.swap.flat D ht,L.2.1]
  push_cast;ring

end Shore

end Ridge38

end Oda.Concrete.Smooth
