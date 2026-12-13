import J12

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

theorem clash (B : S.Side z u (-p)) (ha : A.owes a) (hb : B.owes b)
    (hx : 0 < B.x) {i : I} (hi : a i < 0) (hd' : S.D z i ≤ 4)
    (hm : neg (S.D z) a = S.D z i) (hn : ¬ S.correction z) :
    let R := value (S.D z) u
    (A.x * (S.D z i:ℝ) + B.x * (neg (S.D z) b:ℝ) ≤ R) ∨
    (A.x * (S.D z i:ℝ) + 3*B.x ≤ R ∧ ((S.D z i:ℝ)+3)*B.x ≤ R) ∨
    (B.loss ≤ 7*B.x ∧ 2*(S.D z i:ℝ)*B.x ≤ R) := by
  classical
  have h₀ := Tariff.small_neg hd hi (by omega)
  have h₁ : A.x ≤ u i := by
    have := ha.2 i
    rw [h₀.1,Int.cast_neg,Int.cast_one] at this;linarith [A.hv i]
  by_cases hbi : 0 ≤ b i
  · left
    have := Tariff.add_pay (i:=i) hd B.hu B.hv hb.2 A.x
      (by rw [max_eq_right (by omega : -b i ≤ 0),Int.cast_zero,mul_zero,zero_add];exact h₁)
    linarith
  right
  by_cases hs : ∀ j, j ≠ i → 0 ≤ b j
  · right
    have he : b i ≠ -1 := by
      intro he
      exact ha.1.reverse_side.forbid hb.1 (by decide) hn hd' (by simp only [he,h₀.1];norm_num)
        (fun j hj => (neg_nonpos.mpr (h₀.2.2 j hj)).trans (hs j hj))
    refine ⟨B.unusual hx hb (by omega : b i < 0) he hs,?_⟩
    have hm' : S.D z i * 2 ≤ neg (S.D z) b :=
      (mul_le_mul_of_nonneg_left (by omega : 2 ≤ -b i) (by have := hd i;omega)).trans
        (Tariff.single (a:=fun j => -b j) hd (by omega : 0 < -b i))
    have := B.weighted hd hb hm';push_cast at this;linarith
  left
  push Not at hs
  obtain ⟨j,hj,hbj⟩ := hs
  have hn' := Tariff.dual (a:=fun l => -b l) hd (neg_pos.mpr hbj) (neg_pos.mpr (lt_of_not_ge hbi)) hj
  have hdb : S.D z i + 3 ≤ neg (S.D z) b := by
    have : S.D z j ≤ S.D z j * -b j := Tariff.low (a:=fun l => -b l) (neg_pos.mpr hbj) (hd j)
    have : S.D z i ≤ S.D z i * -b i := Tariff.low (a:=fun l => -b l) (neg_pos.mpr (lt_of_not_ge hbi)) (hd i)
    change S.D z j * -b j + S.D z i * -b i ≤ neg (S.D z) b at hn'
    have := hd j;omega
  have he := B.weighted hd hb hdb
  push_cast at he
  refine ⟨?_,he⟩
  have h₃ : (b j:ℝ) ≤ -1 := by exact_mod_cast (show b j ≤ -1 by omega)
  have h₄ : B.x ≤ u j := by nlinarith [B.hv j,hb.2 j]
  have h₅ := Tariff.add_pay (i:=j) hd A.hu A.hv ha.2 B.x
    (by rw [max_eq_right (neg_nonpos.mpr (h₀.2.2 j hj)),Int.cast_zero,mul_zero,zero_add];exact h₄)
  rw [hm] at h₅
  have h₆ : (3:ℝ) ≤ S.D z j := by exact_mod_cast hd j
  nlinarith

end Side

end Oda.Concrete.Smooth

