import M212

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

theorem last_cap : dial Q y₀ y₁ w 1 < b+1:=by
  have b₀:=L.board.low.2.1
  obtain ⟨e₀,e₁⟩:=(A.spear b₀).test_b
  obtain ⟨low,_,lt⟩:=L.bottom_pair A R J K M hf C e g
  have t:=sub_pos.mpr (L.lead A R J K M hf C e g).2
  have ha:(0:ℝ)<a:=Int.cast_pos.mpr L.ha
  have h₀:(0:ℝ)< -(N P.b P.f:ℝ):=by exact_mod_cast neg_pos.mpr e₁
  have lt₁:=mul_lt_mul_of_pos_right (Int.cast_lt.mpr (L.behind A R J K M hf C e g)) t
  have t₁:=lt
  rw [L.link.col₁,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_mul] at t₁
  have vt:(N P.b P.e:ℝ)*(dial Q y₀ y₁ u 1-1)< -(N P.b P.f:ℝ):=by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [t₁,mul_lt_mul_of_pos_left low h₀]
  apply lt_of_mul_lt_mul_left _ h₀.le
  linarith only [lt,lt₁,vt]

theorem decrease : 0<drift m y₀ y₁ (asTone w)-b*drift m y₀ y₁ (asTone u):=by
  obtain ⟨ht,hw⟩:=L.high_side A R J K M hf C e g
  have hp:b*(u y₁-u (X P.a))≤w y₁-w (X P.a):=by
    rcases le_or_gt (u y₁-u (X P.a)) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos L.hb.le h).trans (L.hb.trans hw).le
    exact (L.sharp_lower A R C.right.hi.1 ht).2 h
  have hp':(b:ℝ)*((u y₁-u (X Q.a):ℤ):ℝ)≤((w y₁-w (X Q.a):ℤ):ℝ):=by
    rw[L.wg,L.ug];exact_mod_cast hp
  rw[C.right.dial_high Q u,C.right.dial_high Q w] at hp'
  have e':=(L.bottom_pair A R J K M hf C e g).2.1
  rw[dial_one,dial_one] at e'
  by_contra! hn
  have hk:(0:ℝ)≤((m y₁-s:ℤ):ℝ)-1:=by
    have hh:1≤m y₁-s:=by have :=C.right.f;omega
    exact sub_nonneg.mpr (by exact_mod_cast hh)
  linarith only [e',hp',mul_nonpos_of_nonneg_of_nonpos hk hn]
end Lane

end Oda.Concrete.Smooth

