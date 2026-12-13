import J9

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Side
variable (A : S.Side z u p)
    (hd : ∀ i, 3 ≤ S.D z i) (hp : S.foreignRow z p) (hn : ¬ S.correction z)
include hd

theorem extra {i : I} (ha : A.owes a) (hb : A.pays b) (hi : b i < 0)
    (he : a i ≤ 0) :
    A.x * (neg (S.D z) a:ℝ) + 3*A.y ≤ value (S.D z) u := by
  have h₁ : A.y ≤ A.v i := by
    have h₂ : (b i:ℝ) ≤ -1 := by exact_mod_cast (show b i ≤ -1 by omega)
    nlinarith [hb.2 i,A.hw i,A.hy]
  have h₃ : (3:ℝ) ≤ S.D z i := by exact_mod_cast hd i
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ A.hy)).trans
    (Tariff.add_pay (i:=i) hd A.hu A.hv ha.2 A.y ?_)
  rw [max_eq_left (by omega : 0 ≤ -a i),Int.cast_neg];linarith [ha.2 i]

theorem share {i : I} (ha : A.owes a) (hb : A.pays b) (hi : b i < 0)
    (he : a i ≤ 1) :
    A.x * (neg (S.D z) a:ℝ) + (S.D z i:ℝ)*(A.y-A.x) ≤ value (S.D z) u := by
  have h₁ : A.y ≤ A.v i := by
    have h₂ : (b i:ℝ) ≤ -1 := by exact_mod_cast (show b i ≤ -1 by omega)
    nlinarith [hb.2 i,A.hw i,A.hy]
  apply Tariff.add_pay (i:=i) hd A.hu A.hv ha.2
  by_cases hx : a i ≤ 0
  · rw [max_eq_left (by omega : 0 ≤ -a i),Int.cast_neg];linarith [ha.2 i,A.hx]
  rw [max_eq_right (by omega : -a i ≤ 0),Int.cast_zero,mul_zero]
  have ht := ha.2 i
  rw [show a i = 1 by omega,Int.cast_one] at ht;linarith

include hp hn in
theorem tiny (ha : A.owes a) (hm : neg (S.D z) a = 3) :
    A.loss ≤ value (S.D z) u + 4*A.x := by
  unfold loss
  rcases A.hy.eq_or_lt with h|h
  · linarith [A.low hd]
  obtain ⟨b,hb⟩ := A.second h
  have h₀ := hb.1.three hd hp
  have h₁ := (balance (S.D z) a).trans ha.1.cost
  obtain ⟨i,hi,he⟩ : ∃ i, b i < 0 ∧ a i ≤ 0 := by
    by_contra! hh
    rcases Tariff.neg_cases (a:=b) hd with h'|⟨i,hi,_⟩
    · omega
    have hai : 0 < a i := hh i hi
    obtain ⟨h₂,h₃,h₄⟩ := Tariff.small hd hai (by omega)
    exact ha.1.forbid hb.1 (by decide) hn (i:=i) (by omega) (by omega)
      (fun j hj => (h₄ j hj).trans (le_of_not_gt (fun h => (h₄ j hj).not_gt (hh j h))))
  have := A.extra hd ha hb hi he
  rw [hm] at this;norm_num at this;linarith

end Side

end Oda.Concrete.Smooth

