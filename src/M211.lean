import M210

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

theorem bottom_pair :
    -(a:ℝ)<dial Q y₀ y₁ w 1-b*dial Q y₀ y₁ u 1 ∧
    dial Q y₀ y₁ w 1-b*dial Q y₀ y₁ u 1<0 ∧
    (-(N P.b P.f:ℝ))*(dial Q y₀ y₁ w 1-b)<N P.b Q.e*(dial Q y₀ y₁ u 1-1):=by
  obtain ⟨_,hb,_,hd⟩:=L.board.low
  obtain ⟨e₀,e₁⟩:=(A.spear hb).test_b
  obtain ⟨d₀,d₁⟩:=(A.spear hd).test_d
  have h₀:=L.bottom_test A R C P.b hb
  have h₁:=L.bottom_test A R C P.d hd
  rw [←Int.cast_sub,←map_sub,←Pane.e] at h₀
  rw [P.d_eq,map_add,map_add,Int.cast_add,Int.cast_add] at h₁
  rw [L.link.col₁,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_mul] at h₀ h₁
  have z:=sub_pos.mpr (L.lead A R J K M hf C e g).2
  have ha:(0:ℝ)<a:=Int.cast_pos.mpr L.ha
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    linarith only [h₁,mul_pos (mul_pos ha (Int.cast_pos.mpr d₀)) z,
      mul_le_mul_of_nonneg_left hh (Int.cast_nonneg d₁.le)]
  · by_contra! hh
    linarith only [h₀,mul_pos (mul_pos ha (Int.cast_pos.mpr e₀)) z,
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr e₁.le) hh]
  rw [L.link.col₁,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_mul]
  linarith only [h₀]
end Lane

end Oda.Concrete.Smooth

