import M205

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

theorem transfer_eq (J:Glint p q n F) (h:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁):
    F Q.e*(drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u))=
      -F P.f*(drift n x₀ x₁ (asTone w)+drift m y₀ y₁ (asTone w)):=by
  have a0:=L.scale A R J h.left 0
  have a1:=L.scale A R J h.left 1
  have b0:=L.reflect.scale A R (J.flip L.board.row) h.right 0
  have b1:=L.reflect.scale A R (J.flip L.board.row) h.right 1
  rw [reach_one,dial_one,dial_one] at a1 b1
  simp only [Pane.swap,Pane.e,Pane.f,AddMonoidHom.neg_apply,reach_neg,drift_neg] at a0 a1 b0 b1
  rw [Pane.e,Pane.f]
  linarith only [a0,a1,b0,b1,congrArg ((a:ℝ)*·) (h.drift_cancel L.board.row)]

theorem transfer (J:Glint p q n F) (h:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u)):
    0≤drift n x₀ x₁ (asTone w)+drift m y₀ y₁ (asTone w):=by
  have h₁:=mul_nonneg (L.steepF J).1.le e
  rw[L.transfer_eq A R J h] at h₁
  exact nonneg_of_mul_nonneg_right h₁ (neg_pos.mpr (L.steepF J).2.1)

theorem start (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F)
    (h:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u)):
    1≤dial P x₀ x₁ u 0:=by
  have h₀:=(L.base_pos A R J K M hf h.left).2
  have h₁:=(L.reflect.base_pos A R (J.flip L.board.row) M
    (by rw[Bool.not_not,neg_neg];exact K) hf.rev h.right).2
  have g:=L.reflect.slope_bound A R h.right h₁
  exact L.stake A R h.left h₀ (by linarith) (L.slope_bound A R h.left h₀)
end Lane

end Oda.Concrete.Smooth

