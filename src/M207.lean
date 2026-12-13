import M206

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

theorem chase (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F)
    (h:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u))
    (g:F Q.f≤0):dial P x₀ x₁ w 0<dial Q y₀ y₁ w 1 ∧ dial P x₀ x₁ u 0<dial Q y₀ y₁ u 1:=by
  have g₁:=L.transfer A R J h e
  have g₂:1≤dial Q y₀ y₁ w 0:=L.reflect.start A R (J.flip L.board.row) M
    (by rw[Bool.not_not,neg_neg];exact K) hf.rev h.flip (by rw[add_comm];exact g₁)
  have g₃:=L.peak A R J K hf h.left g
  rw[dial_one] at g₃
  have lt:dial P x₀ x₁ w 0<dial Q y₀ y₁ w 1:=by rw[dial_one];linarith
  refine ⟨lt,?_⟩
  by_contra! hn
  have a0:=L.scale A R J h.left 0
  have b1:=L.reflect.scale A R (J.flip L.board.row) h.right 1
  have gap:=h.margin (l:=0) (k:=1) le_rfl zero_le_one zero_le_one le_rfl
  have m₁:=mul_lt_mul_of_pos_left lt (neg_pos.mpr (L.steepF J).2.1)
  have m₂:=mul_le_mul_of_nonneg_left hn (L.steepF J).1.le
  simp only [Pane.swap,Pane.e,Pane.f,AddMonoidHom.neg_apply,reach_neg,dial] at a0 b1 m₁ m₂
  linarith only [a0,b1,m₁,m₂,mul_lt_mul_of_pos_left gap (Int.cast_pos.mpr L.ha : (0:ℝ)<a)]

theorem over (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F)
    (h:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u))
    (g:F Q.f≤0) : F P.e<0:=by
  by_contra! hn
  have ht:1<dial Q y₀ y₁ u 1:=(L.start A R J K M hf h e).trans_lt (L.chase A R J K M hf h e g).2
  exact ht.not_ge (L.reflect.peak A R (J.flip L.board.row) M hf.rev h.right
    (show -F P.e≤0 from neg_nonpos.mpr hn)).le
end Lane

end Oda.Concrete.Smooth

