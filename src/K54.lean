import K53

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

omit [Fintype I] in
theorem force_low {p q : ℤ} (ha : 0<a) (hb : 0<b)
    (hp : p≤t) (hq : q≤s) (hc : a*t+b*s≤a*p+b*q) : p=t ∧ q=s := by
  refine ⟨hp.eq_or_lt.resolve_right (fun e => ?_),hq.eq_or_lt.resolve_right (fun e => ?_)⟩
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left e ha)
      (mul_le_mul_of_nonneg_left hq hb.le)).not_ge hc
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp ha.le)
    (mul_lt_mul_of_pos_left e hb)).not_ge hc

namespace Ask
variable (A : S.Ask z i j h k a b m)
include A

theorem share (M : S.Board v i j h k) (hz : S.Near z i j)
    (ha : 0<a) (hb : 0<b) (hl : S.PairedList i j h k) :
    S.Offer z i j h k a b m := by
  have proj (t s : ℤ) (hp : S.Pos i j h k 2 1 t s) (he : a*t+b*s=m) :
      S.Pos i j h k 1 2 t s := by
    obtain ⟨p,q,Q,hp,hq⟩ := hl rfl hp
    obtain ⟨rfl,rfl⟩ := force_low ha hb hp hq (he.trans_le
      (A.low (Q (by omega) (by omega) rfl)))
    exact Q (by omega) (by omega) rfl
  obtain ⟨p,q,r,u,P,R,hpr,_,h₁,h₂⟩ := A.rim M ha hb
  obtain ⟨t,s,T,he⟩ := A.under M hz ha.le hb.le (by omega)
  obtain ⟨a',b',Q,ha',hb'⟩ := hl rfl T
  have hu : m ≤ a*t+b*s := (A.low (Q (by omega) (by omega) rfl)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha' ha.le) (mul_le_mul_of_nonneg_left hb' hb.le))
  exact Offer.make (proj p q P h₁) (proj r u R h₂) (.inl hpr.ne) (h₁.trans h₂.symm)
    (h₁.trans_le (hu.trans he.le))

end Ask

end Oda.Concrete.Smooth

