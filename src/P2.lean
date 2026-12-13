import P1

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LowChart
variable (L : S.LowChart i t w H P Q J) (F : Frame S i j h k v w H)
include L F

theorem eval (R : L4 →+ ℤ) (hx : S.OnLayer i t x) :
    R x - R w = S.sl j x * R (S.step v j) + S.sl h x * R (S.step v h)
      + S.sl k x * R (S.step v k) := F.eval R (hx.2.trans L.base.2.symm)

theorem thin (miss : ∀ x, S.OnLayer i t x → H x - H w = 1 → S.sl j x = 0) :
    P (S.step v j) + Q (S.step v j) ≤ 1 ∧
    P (S.step v h) + Q (S.step v h) = 0 ∧
    P (S.step v k) + Q (S.step v k) = 0 := by
  let R := P+Q
  have aux (x : L4) (hx : S.OnLayer i t x) (h1 : H x-H w=1) (r : L4 →+ ℤ) :
      S.sl h x * r (S.step v h) + S.sl k x * r (S.step v k) = r x - r w := by
    rw [L.eval F r hx,miss x hx h1,zero_mul,zero_add]
  have zero (x : L4) (hx : S.OnLayer i t x) (h1 : H x-H w=1) :
      S.sl h x * R (S.step v h) + S.sl k x * R (S.step v k) = 0 := by
    rw [aux x hx h1,show R=P+Q from rfl,AddMonoidHom.add_apply,AddMonoidHom.add_apply]
    linarith [(L.strip x hx h1).1]
  obtain ⟨x,hx,hx1,hx0⟩ := L.left
  obtain ⟨y,hy,hy1,hy0⟩ := L.right
  obtain ⟨hh,hk⟩ := two_rows ((aux _ hx hx1 H).trans hx1)
    ((aux _ hx hx1 Q).trans hx0) ((aux _ hy hy1 Q).trans hy0) (zero _ hx hx1) (zero _ hy hy1)
  refine ⟨?_,hh,hk⟩
  obtain ⟨d,e,h1⟩ := L.unit
  have he := F.eval (x:=w+d) R (by rw [S.sl_add,e,sub_zero])
  rw [map_add,add_sub_cancel_left,hh,hk,mul_zero,mul_zero,add_zero,add_zero] at he
  change R d=1 at h1
  have hd : R (S.step v j) ∣ 1 := ⟨_,h1.symm.trans (he.trans (mul_comm _ _))⟩
  change R (S.step v j) ≤ 1
  by_contra! hh
  exact hh.ne' (Int.eq_one_of_dvd_one (by omega) hd)

omit F in
theorem frame : ∃ (v : V) (j h k : I), Frame S i j h k v w H := by
  obtain ⟨v,hv,hm⟩ := S.base_top i (-H)
  obtain ⟨j,h,k,M⟩ := single_board hv
  have pos (l : I) (hl : l ≠ i) : 0 ≤ H (S.step v l) := by
    simpa only [speed,AddMonoidHom.neg_apply,neg_neg] using hm l hl
  have hz : S.Pos i j h k t 0 0 0 := by
    rcases L.slab with e|e
    · rw [e]; exact M.at_corner
    rw [e]; exact M.unit
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := hz
  have F : Frame S i j h k v x H := ⟨M,pos,hj,hh,hk⟩
  have he := F.eval (x:=w) H (L.base.2.trans hi.symm)
  have nn := (S.sl_iff w).mp L.base.1
  have eu : x=w := L.min x ⟨hx,hi⟩ (by
    linarith only [he,
      mul_nonneg (nn j) (pos j M.ij.symm),mul_nonneg (nn h) (pos h M.ih.symm),
      mul_nonneg (nn k) (pos k M.ik.symm)])
  exact ⟨v,j,h,k,eu ▸ F⟩

end LowChart

end Oda.Concrete.Smooth
