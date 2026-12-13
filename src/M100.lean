import M99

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

theorem Orders.keep_top (O:Orders A U r F) (hx:x∈Above A U r) (hy:y∈A)
    (h:F x≤F y):r < U y:=by
  by_contra! he
  exact (O x hx y ⟨hy,he⟩).not_ge h

theorem Orders.keep_bot (O:Orders A U r F) (hx:x∈Below A U r) (hy:y∈A)
    (h:F y≤F x):U y ≤ r:=by
  by_contra! he
  exact (O y ⟨hy,he⟩ x hx).not_ge h

namespace Swing
variable {w:Bool} (D:Swing A U r F w)

theorem against' (J:Swing E U s (-F) w) {v:Bool} (D:Swing A U r F v)
    (O:Orders A U r F) :0<J.forward D.step:=by
  rw[forward,spur_at,AddMonoidHom.neg_apply,neg_neg]
  exact add_pos (D.inc' O) (mul_pos J.pos D.inc)

theorem hi_sub (O:Orders A U r F) (he:D.hi-f∈A) (hf:F f<0):U f<U D.step:=by
  have hh:=O.keep_top (x:=D.hi) ⟨D.high.1,D.up⟩ he (by rw [map_sub];linarith only [hf])
  rw [map_sub] at hh
  rw [step,map_sub];linarith only [hh,D.cut]

theorem lo_add (O:Orders A U r F) (he:D.lo+f∈A) (hf:F f<0):U f<U D.step:=by
  have hh:=O.keep_bot (x:=D.lo) ⟨D.low.1,D.cut⟩ he (by rw [map_add];linarith only [hf])
  rw [map_add] at hh
  rw [step,map_sub];linarith only [hh,D.up]

theorem hi_add (O:Orders A U r F) (he:D.hi+f∈A) (hf:0<U f):-F f<F D.step:=by
  have hh:r<U (D.hi+f):=by rw[map_add];linarith only [hf,D.up]
  have ht:=O _ ⟨he,hh⟩ _ ⟨D.low.1,D.cut⟩
  rw [map_add] at ht
  rw [step,map_sub];linarith only [ht]

theorem lo_sub (O:Orders A U r F) (he:D.lo-f∈A) (hf:0<U f):-F f<F D.step:=by
  have hh:U (D.lo-f)≤r:=by rw[map_sub];linarith only [hf,D.cut]
  have ht:=O _ ⟨D.high.1,D.up⟩ _ ⟨he,hh⟩
  rw [map_sub] at ht
  rw [step,map_sub];linarith only [ht]

end Swing

end Oda.Concrete.Smooth

