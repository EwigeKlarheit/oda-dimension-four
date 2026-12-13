import M114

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

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}


theorem Swing.corner {C:Set L4} (D:Swing A U r F b) (L:A⊆C) (O:Orders C U r F) (P:Orders E U s (-F))
    (hx:x∈E) (he:D.step=e ∨ D.step= -e) (hm:x+f∈E) (hn:x+f+e∈E)
    (hd:D.hi+f∈C) (hd':D.hi+f+e∈C):
    (U x≤s ↔ U (x+f)≤s) ∧ (U x≤s ↔ U (x+f+e)≤s):=by
  rcases he with h|h
  · subst e;exact D.wall L O P hx hm hn hd
  rw[add_assoc] at hn hd'
  have ha:=D.wall L O P hx hn (by simpa only [h,← add_assoc,add_neg_cancel_right] using hm) hd'
  simpa only [h,← add_assoc,add_neg_cancel_right] using ha.symm

theorem Swing.trace (D:Swing A U r F b) (O:Orders A U r F) (P:Orders E U s (-F))
    (he:D.step=e ∨ D.step= -e) (hx:x∈E) (hy:x+t • e∈E) (ht:0≤t):
    U x≤s ↔ U (x+t • e)≤s:=by
  have hp:0≤(t:ℝ):=Int.cast_nonneg ht
  have h₁:=D.inc;have h₂:=D.inc' O
  rcases he with he|he
  · subst e
    exact P.paired hx hy (by rw[map_add,map_zsmul,zsmul_eq_mul];exact le_add_of_nonneg_right (mul_nonneg hp h₁.le)) (by rw[map_add,map_zsmul,zsmul_eq_mul];exact le_add_of_nonneg_right (mul_nonneg hp h₂.le))
  rw[he,map_neg] at h₁ h₂
  exact (P.paired hy hx (by rw[map_add,map_zsmul,zsmul_eq_mul];exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp (neg_pos.mp h₁).le)) (by rw[map_add,map_zsmul,zsmul_eq_mul];exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp (neg_pos.mp h₂).le))).symm

end Oda.Concrete.Smooth

