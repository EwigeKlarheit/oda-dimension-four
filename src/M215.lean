import M214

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

theorem low_tall : b*(t-n x₀+1)+a≤w x₀-w (X P.a):=by
  have hi:=sub_nonneg.mpr C.left.e
  have h₀:=(L.low_large A R J K M hf C e g).2
  have h₁:b*(u x₀-u (X P.a))<w x₀-w (X P.a):=by
    exact_mod_cast L.positive_L A R J K M hf C e g
  obtain ⟨v,hv,_⟩:=L.at_site A R C.left.lo.1
  rw[hv] at h₁ ⊢
  have hv₀:v≤ -1:=by
    by_contra! hn
    linarith only [h₁,mul_nonneg L.ha.le (show 0≤v by omega)]
  have hm:t-n x₀+1≤u x₀-u (X P.a):=by nlinarith [L.ha]
  linarith only [mul_le_mul_of_nonneg_left hm L.hb.le,mul_le_mul_of_nonneg_left hv₀ L.ha.le]

theorem stopped : False:=by
  have hi:=sub_nonneg.mpr C.left.e
  have hx:(b:ℝ)*(((t-n x₀:ℤ):ℝ)+1)+a≤((w x₀-w (X P.a):ℤ):ℝ):=by
    exact_mod_cast L.low_tall A R J K M hf C e g
  rw[dial_low P x₀ x₁] at hx
  have hs:=L.transfer A R J C e
  have hy:1≤dial Q y₀ y₁ w 0:=L.reflect.start A R (J.flip L.board.row) M
    (by rw[Bool.not_not,neg_neg];exact K) hf.rev C.flip (by rw[add_comm];exact hs)
  have hc:=L.last_cap A R J K M hf C e g
  rw[dial_one] at hc
  have hl:=L.peak A R J K hf C.left g
  rw[dial_one] at hl
  have h₁: -drift n x₀ x₁ (asTone w)<b:=by linarith only [hs,hc,hy]
  linarith only [hx,hl,h₁,show (1:ℝ)≤a by exact_mod_cast L.ha,
    mul_le_mul_of_nonneg_left h₁.le (Int.cast_nonneg hi)]
end Lane

end Oda.Concrete.Smooth

