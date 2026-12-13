import J11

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

include hp hn in
theorem large (ha : A.owes a) (hm : 5 ≤ neg (S.D z) a) :
    A.loss ≤ 2*value (S.D z) u := by
  have hl := A.weighted hd ha hm;norm_num at hl
  have hx := A.hx
  by_cases ht : 8 ≤ neg (S.D z) a
  · have := A.weighted hd ha ht;norm_num at this
    linarith [A.general hd hp]
  unfold loss
  rcases A.hy.eq_or_lt with h|h
  · linarith
  obtain ⟨b,hb⟩ := A.second h
  by_cases h₀ : 6 ≤ neg (S.D z) b
  · have := A.paid hd (b:=b) hb h₀;norm_num at this;linarith
  have h₂ := hb.1.three hd hp
  rcases Tariff.neg_cases (a:=b) hd with h₃|⟨i,hi,hc⟩
  · omega
  obtain ⟨hbi,_,hb'⟩ := Tariff.small_neg hd hi (by omega)
  have h₁ := (balance (S.D z) a).trans ha.1.cost
  have hai : a i ≤ 1 := by
    by_contra! ht'
    have hmul : S.D z i *2 ≤ S.D z i*a i :=
      mul_le_mul_of_nonneg_left (by omega) (by have := hd i;omega)
    have hpos : 0 < a i := by omega
    have := Tariff.single hd hpos
    apply ha.1.forbid hb.1 (by decide) hn (i:=i) (by omega) (by omega)
    intro j hj;refine le_trans ?_ (hb' _ hj)
    by_contra! hj'
    have := Tariff.dual hd hj' hpos hj
    have := Tariff.low hj' (hd j)
    have := hd i;have := hd j;omega
  have he := A.share hd ha hb hi hai
  have hu := mul_le_mul_of_nonneg_left (show (5:ℝ) ≤ neg (S.D z) a by exact_mod_cast hm) hx
  have hi' := hd i
  have h₃ : S.D z i = 3 ∨ S.D z i = 4 ∨ S.D z i = 5 := by omega
  rcases h₃ with h₃|h₃|h₃ <;> rw [h₃] at he <;> norm_num at he <;> linarith

end Side

end Oda.Concrete.Smooth

