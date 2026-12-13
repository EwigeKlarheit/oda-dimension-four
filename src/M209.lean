import M208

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

omit [Fintype I] [Fintype α] A R K M hf C e g in
theorem origin : F Q.e= -b*F P.f-a*F P.e:=by
  have p₀:=L.reflect.vertical (J.flip L.board.row)
  change - -F Q.e= b*(-F P.f)+a*(-F P.e) at p₀
  linarith only [p₀]

omit [Fintype I] [Fintype α] A R K M hf C e g in
theorem choose_dir : F Q.f≤0 ∨ (-F) P.e≤0:=by
  by_cases h0:F Q.f≤0
  · exact .inl h0
  right
  rw[AddMonoidHom.neg_apply]
  have h₁:=L.vertical J
  have h₂:=L.origin J
  obtain ⟨h₃,h₄,_⟩:=L.steepF J
  have ha:(0:ℝ)<a:=Int.cast_pos.mpr L.ha
  have hb:(1:ℝ)≤b:=by exact_mod_cast L.hb
  have hc:(1:ℝ)≤c:=by exact_mod_cast L.hc
  by_contra! he
  linarith only [h₁,h₂,mul_pos ha (lt_of_not_ge h0),mul_pos ha he,
    mul_le_mul_of_nonneg_right hb (neg_pos.mpr h₄).le,
    mul_le_mul_of_nonneg_right hc h₃.le]

theorem steep_over : (b:ℝ)*(-F P.f)< F Q.e:=by
  linarith only [L.origin J,
    mul_neg_of_pos_of_neg (Int.cast_pos.mpr L.ha : (0:ℝ)<a) (L.over A R J K M hf C e g)]

theorem base_over : (b:ℝ)*dial P x₀ x₁ u 0 < dial P x₀ x₁ w 0:=by
  have h₁:=L.lower_tilt A R J K M hf C.left
  have h₂:=mul_lt_mul_of_pos_right (L.steep_over A R J K M hf C e g)
    (L.base_pos A R J K M hf C.left).1
  apply lt_of_mul_lt_mul_left _ (neg_pos.mpr (L.steepF J).2.1).le
  linarith only [h₁,h₂]

theorem lift_bottom : (b:ℝ)<dial P x₀ x₁ w 0:=by
  linarith only [L.base_over A R J K M hf C e g,
    mul_le_mul_of_nonneg_left (L.start A R J K M hf C e) (Int.cast_nonneg L.hb.le : (0:ℝ)≤b)]

theorem both_drop :
    drift n x₀ x₁ (asTone w)<0 ∧ 0<drift m y₀ y₁ (asTone w):=by
  have h₀:=L.peak A R J K hf C.left g
  rw[dial_one] at h₀
  have hb:(1:ℝ)≤b:=by exact_mod_cast L.hb
  have h₁:=L.lift_bottom A R J K M hf C e g
  have h₂:=L.transfer A R J C e
  constructor <;> linarith only [h₀,hb,h₁,h₂]
end Lane

end Oda.Concrete.Smooth

