import M213

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
variable (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F)
    (C:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u))
    (g:F Q.f≤0)
include J K M hf C e g

theorem low_large :
    0<w x₀-w (X P.a) ∧ a*(t-n x₀)<u x₀-u (X P.a):=by
  have hi:=sub_nonneg.mpr C.left.e
  have hw:0<w x₀-w (X P.a):=by
    have h₀:=(L.both_drop A R J K M hf C e g).1
    have h₁:=(L.base_pos A R J K M hf C.left).2
    apply (Int.cast_pos (R:=ℝ)).mp
    rw[dial_low P x₀ x₁]
    linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg hi) h₀.le]
  have hp:=(mul_pos L.steep.2.1 hw).trans (L.pressure A R C.left.lo.1 C.left.e)
  have hx:=pos_of_mul_pos_right hp ((mul_pos L.hb L.steep.2.1).trans L.steep.1).le
  exact ⟨hw,by linarith only [hx]⟩

theorem positive_L :
    (b:ℝ)*((u x₀-u (X P.a):ℤ):ℝ)<((w x₀-w (X P.a):ℤ):ℝ):=by
  have hi:=sub_nonneg.mpr C.left.e
  have ha:=L.low_large A R J K M hf C e g
  have hu:((t-n x₀:ℤ):ℝ)<((u x₀-u (X P.a):ℤ):ℝ):=by
    exact_mod_cast (by nlinarith [L.ha,ha.2] : t-n x₀<u x₀-u (X P.a))
  have gle:=L.reflect.slope_bound A R C.right (L.reflect.base_pos A R
    (J.flip L.board.row) M (by rw[Bool.not_not,neg_neg];exact K) hf.rev C.right).2
  have hv:((t-n x₀:ℤ):ℝ)*drift m y₀ y₁ (asTone u)<((u x₀-u (X P.a):ℤ):ℝ):=by
    linarith only [hu,mul_le_mul_of_nonneg_left gle.le (Int.cast_nonneg hi)]
  have hl:=L.lower_tilt A R J K M hf C.left
  have hs:=L.transfer_eq A R J C
  have hd:=L.decrease A R J K M hf C e g
  have hf₀:=neg_pos.mpr (L.steepF J).2.1
  rw[dial_low P x₀ x₁] at hv
  rw[dial_low P x₀ x₁,dial_low P x₀ x₁]
  apply lt_of_mul_lt_mul_left _ hf₀.le
  linarith only [hl,congrArg (((t-n x₀:ℤ):ℝ)*·) hs,
    mul_lt_mul_of_pos_left hv (sub_pos.mpr (L.steep_over A R J K M hf C e g)),
    mul_nonneg (Int.cast_nonneg hi) (mul_pos hf₀ hd).le]
end Lane

end Oda.Concrete.Smooth

