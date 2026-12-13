import P2

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LowChart
variable (L : S.LowChart i t w H P Q J) (F : Frame S i j h k v w H)
include L F

theorem skip (hj : 1 < H (S.step v j)) :
    P (S.step v j) + Q (S.step v j) ≤ 1 ∧
    P (S.step v h) + Q (S.step v h) = 0 ∧
    P (S.step v k) + Q (S.step v k) = 0 := by
  apply L.thin F
  intro x hx eq
  have nn := (S.sl_iff _).mp hx.1
  have hh := mul_nonneg (nn h) (F.pos _ F.board.ih.symm)
  have hk := mul_nonneg (nn k) (F.pos _ F.board.ik.symm)
  by_contra hn
  have p := le_mul_of_one_le_left (by omega : 0 ≤ H (S.step v j))
    (show 1 ≤ S.sl j x by have := nn j; omega)
  linarith only [L.eval F H hx,hh,hk,eq,p,hj]

theorem axis (p : S.Pos i j h k t 1 0 0) :
    1 ≤ H (S.step v j) ∧ J (S.step v j) ≤ 0 := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := p
  have hxt : S.OnLayer i t x := ⟨hx,hi⟩
  have eq (R : L4 →+ ℤ) : R x - R w = R (S.step v j) := by
    rw [L.eval F R hxt,hj,hh,hk,one_mul,zero_mul,zero_mul,add_zero,add_zero]
  have he : 1 ≤ H (S.step v j) := by
    by_contra! hn
    have hxw := L.min x hxt (by have := eq H; omega)
    rw [hxw,F.zj] at hj; contradiction
  refine ⟨he,?_⟩
  by_contra! gain
  have h := L.gain x hxt (by have := eq J; omega)
  rcases he.eq_or_lt with e|e
  · have h₁ := L.strip x hxt (by have := eq H; omega); omega
  have hr := (L.skip F e).1
  have := eq P
  have := eq Q
  omega

theorem failed (hk : 0 < J (S.step v j)) :
    t=1 ∧ ¬ S.Pos i j h k 1 1 0 0 := by
  have hm : ¬ S.Pos i j h k t 1 0 0 := fun p => hk.not_ge (L.axis F p).2
  rcases L.slab with e|e
  · rw [e] at hm
    exact (hm F.board.switch.unit.switch).elim
  exact ⟨e,by rwa [e] at hm⟩

/-- If an increase is carried by a transfer to the j column from h,
then h can only be at unit height. -/
theorem transfer_low (b : S.Pos i j h k t c 1 0)
    (large : 0 < c * J (S.step v j) + J (S.step v h)) :
    H (S.step v h) ≤ 1 := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := b
  have ht : S.OnLayer i t x := ⟨hx,hi⟩
  have eq (R : L4 →+ ℤ) : R x - R w = c * R (S.step v j) + R (S.step v h) := by
    rw [L.eval F R ht,hj,hh,hk,one_mul,zero_mul,add_zero]
  have high := L.gain x ht (by have := eq J; omega)
  by_contra! hp
  obtain ⟨hu,_,hj⟩ := L.skip F.rotate hp
  have eh := congrArg (fun u : ℤ => c*u) hj
  dsimp only at eh
  rw [mul_add,mul_zero] at eh
  have := eq P
  have := eq Q
  omega

end LowChart

end Oda.Concrete.Smooth
