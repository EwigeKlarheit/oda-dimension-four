import P8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {a b c d k n r j p q u v f t : ℤ}

/-- Positive bases of determinant one. -/
structure Basis (a b c d : ℤ) : Prop where
  A : 1 ≤ a
  B : 1 ≤ b
  C : 1 ≤ c
  D : 1 ≤ d
  det : a*d - b*c = 1

theorem Basis.width (M : Basis a b c d) :
    d ≤ c*(b+d-1) ∧ 1 ≤ a*(b+d-1)-b := by
  obtain ⟨ha,hb,hc,hd,he⟩ := M
  constructor
  · nlinarith [le_mul_of_one_le_left (show 0 ≤ b+d-1 by omega) hc]
  rcases eq_or_lt_of_le ha with e|e
  · subst a
    have := le_mul_of_one_le_left (by omega : 0 ≤ c) hb
    nlinarith
  nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega),
    mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ d-1 by omega)]

theorem Basis.options (M : Basis a b c d) (h : a*(b+d-1)-b=1) :
    (a=2 ∧ b=1 ∧ c=1 ∧ d=1) ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=2) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := M
  have h₁ := le_mul_of_one_le_left (by omega : 0 ≤ c) hb
  have h₂ := le_mul_of_one_le_right (by omega : 0 ≤ b) hc
  rcases eq_or_lt_of_le ha with e|e
  · subst a;right;rw [one_mul] at h he;omega
  left
  have t₁ := le_mul_of_one_le_left (by omega : 0 ≤ b) (show 1 ≤ a-1 by omega)
  have t₂ := le_mul_of_one_le_right (by omega : 0 ≤ a-1) hb
  have t₃ := le_mul_of_one_le_left (by omega : 0 ≤ d-1) ha
  have eq : (a-1)*b+a*(d-1)=1 := by linear_combination h
  have ea : a=2 := by omega
  have ed : d=1 := by omega
  rw [ea,ed] at he;omega

/-- Coordinates of a strict test through a top point relative to the
directions U and T, with height coefficient left arbitrary. -/
def Lower (u v f U T Z : ℤ) : Prop := u*(U-1)-v*T+f*(Z-1)<0
def Upper (u v f U T Z : ℤ) : Prop := u*(U-1)+v*(T-1)+f*(Z-1)<0

/-- k is the height of a site, r=k−m. Allow interpolation also at k=1. -/
theorem lower_join {X Y U T : ℤ}
    (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k) (hj : 0 ≤ j)
    (h : Lower u v f X Y k) (g : Lower u v f U T (-j))
    (en : 0 ≤ (1+j)*(X-1)+(k-1)*(U-1)) :
    0 < (1+j)*Y+(k-1)*T := by
  unfold Lower at *
  have p := mul_neg_of_pos_of_neg (show 0 < 1+j by omega) h
  have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k-1 by omega) g.le
  apply pos_of_mul_pos_right (a:=v) _ hv.le
  linear_combination p + q + mul_nonneg hu.le en

theorem upper_join {X Y U T : ℤ}
    (hk : 1 ≤ k) (hj : 0 ≤ j)
    (h : Upper u v f X Y k) (g : Upper u v f U T (-j)) :
    u*((1+j)*(X-1)+(k-1)*(U-1)) + v*((1+j)*(Y-1)+(k-1)*(T-1)) < 0 := by
  unfold Upper at *
  have p := mul_neg_of_pos_of_neg (show 0 < 1+j by omega) h
  have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k-1 by omega) g.le
  linear_combination p + q

end LastForty

end Oda.Concrete.Smooth
