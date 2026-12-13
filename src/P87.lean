import P86

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem quadrant (lo : F.LowerPair) (hw : F.peak z w)
    (hx : S.LowSite z i β x) (hi : H w<H x) (hu : F.uu w x≤0) :
    F.xx w x<F.zi x*c ∧ F.yy w x<F.zi x*d := by
  let n := N (F.l 6)
  have hk : 0<F.zi x := sub_pos.mpr (show H o<H x from
    (sub_eq_zero.mp hw.1.2.1).symm.trans_lt hi)
  have test (y : L4) (hy : S.LowSite z i β y) :
      F.diag n * F.ui y + F.side n * F.ti y + n s * F.zi y < n s + F.side n := by
    rw [←F.eval _ ((Zone.shelf hy).trans (F.origin A).symm)]
    have h : n y<n (X (F.l 6)) := (A.clean _).site (lo.2.symm ▸ hy)
    simp only [F.p6,map_add,map_zsmul] at h
    simp only [zsmul_eq_mul,Int.cast_id] at h
    unfold side;linarith only [h]
  have p : n (X (F.l 7))<n (X (F.l 6)) := F.strict A 6 7 (by decide)
  have q : n (X (F.l 4))<n (X (F.l 6)) := F.strict A 6 4 (by decide)
  simp only [F.p7,F.p6,F.p4,map_add,map_zsmul] at p q
  simp only [zsmul_eq_mul,Int.cast_id] at p q
  have dg : F.diag n<0 := by unfold diag;linarith only [p]
  have ds : 0<F.side n := by unfold side;linarith only [q]
  have ht : F.tt w x<F.zi x := by
    have g : F.diag n * F.uu w x+F.side n * F.tt w x < F.side n * F.zi x := by
      have tw := test w hw.1.1
      have tx := test x hx
      rw [hw.1.2.1,mul_zero] at tw
      unfold ui ti at tx tw
      unfold uu tt xx yy
      linarith only [tx,mul_le_mul_of_nonneg_left tw.le (show 0≤F.zi x-1 by omega)]
    exact lt_of_mul_lt_mul_left (by
      linarith only [g,mul_nonneg_of_nonpos_of_nonpos dg.le hu] :
        F.side n*F.tt w x<F.side n*F.zi x) ds.le
  have ex : a*F.uu w x+c*F.tt w x=F.xx w x := by
    unfold uu tt;linear_combination F.xx w x * F.det.det
  have ey : b*F.uu w x+d*F.tt w x=F.yy w x := by
    unfold uu tt;linear_combination F.yy w x * F.det.det
  constructor
  · linarith only [ex,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.det.A) hu,
      mul_lt_mul_of_pos_left ht (show 0<c from F.det.C)]
  linarith only [ey,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.det.B) hu,
    mul_lt_mul_of_pos_left ht (show 0<d from F.det.D)]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
