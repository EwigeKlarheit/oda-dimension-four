import J23

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L


omit [Fintype I] in
theorem lower : 2 ≤ T.card := by
  classical
  obtain ⟨v,hi⟩ := S.touches i
  obtain ⟨j,hj,_⟩ := L.base ((S.level_zero _ _).mpr hi)
  have hp := Finset.card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
  by_contra! h
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  obtain ⟨w,hw⟩ := S.touches k
  have he := L.sum w
  rw [hk,Finset.sum_singleton,show S.sl k w = 0 from (S.level_zero _ _).mpr hw] at he
  have hh : 0 ≤ b * S.sl i w := mul_nonneg (by have := L.coeff;omega) (S.level_nonneg i _)
  omega

theorem headroom (hd : ∀ j, 3 ≤ S.D z j) :
    (T.card:ℤ) ≤ 1+2*b ∧ (S.D z i = 3 → (T.card:ℤ) ≤ 1+b) := by
  have h : (T.card:ℤ)*3 ≤ 2 + b*S.D z i := by
    rw [← L.total]
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=T) (f:=fun _ => (3:ℤ)) (fun j _ => hd j))
  have := L.bound
  have hb := L.coeff
  have hd' := hd i
  have hm := L.small
  rcases (show S.D z i = 3 ∨ S.D z i = 4 by omega) with he|he <;> rw [he] at h <;> omega

end Label

end Oda.Concrete.Smooth

