import M86

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

namespace Roof
variable (M:S.Roof v i j h k Q)
include M

theorem flats (ht:t=0 ∨ t=1) (hx:Summit (S.deck i t) Q x):
    S.sl j x =0 ∧ (Q (S.step v h)<0 → S.sl h x=0):=by
  have h₁ (n:I):0≤(S.sl n x:ℝ):= Int.cast_nonneg ((S.sl_iff _).mp hx.1.1 n)
  have h₂:=M.roof_eq ht hx
  rw[M.pitch Q x,hx.1.2] at h₂
  have h₃:=mul_nonpos_of_nonneg_of_nonpos (h₁ k) M.last
  constructor
  · by_contra hn
    have ha:0<(S.sl j x:ℝ):=(h₁ _).lt_of_ne (Ne.symm (Int.cast_ne_zero.mpr hn))
    linarith only [h₂,h₃,mul_neg_of_pos_of_neg ha M.down,
      mul_nonpos_of_nonneg_of_nonpos (h₁ h) M.flat]
  intro hh
  by_contra he
  have ha:0<(S.sl h x:ℝ):=(h₁ _).lt_of_ne (Ne.symm (Int.cast_ne_zero.mpr he))
  linarith only [h₂,h₃,mul_neg_of_pos_of_neg ha hh,mul_nonpos_of_nonneg_of_nonpos (h₁ j) M.down.le]

theorem line (ht:t=0 ∨ t=1) (hx:Summit (S.deck i t) Q x) (hh:Q (S.step v h)<0) (U:Tone):
    U x=U v+t*U (S.step v i)+S.sl k x*U (S.step v k):=by
  obtain ⟨hj,h⟩:=M.flats ht hx
  rw [M.pitch U x,hx.1.2,hj,h hh];simp

end Roof

end Oda.Concrete.Smooth

