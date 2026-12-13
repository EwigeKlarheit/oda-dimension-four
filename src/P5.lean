import P4

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LowChart
variable (L : S.LowChart i t w H P Q J) (F : Frame S i j h k v w H)
include L F

theorem cap (hx : S.OnLayer i t x)
    (a : J (S.step v h) ≤ J (S.step v j)) (b : J (S.step v k) ≤ J (S.step v j)) :
    J x ≤ J w := by
  have nn := (S.sl_iff _).mp hx.1
  have he := L.eval F J hx
  rcases le_or_gt (J (S.step v j)) 0 with h0|h0
  · linarith only [he,mul_nonpos_of_nonneg_of_nonpos (nn j) h0,
      mul_nonpos_of_nonneg_of_nonpos (nn h) (a.trans h0),
      mul_nonpos_of_nonneg_of_nonpos (nn k) (b.trans h0)]
  obtain ⟨one,miss⟩ := L.failed F h0
  obtain ⟨g,c,d,u,y,T⟩ := F.board.triangle_of_missing miss
  have hp := L.no_transfer F one T h0 a
  have hq := L.no_transfer F.swap one T.swap h0 b
  have ht := T.bound (s:=S.sl j x) (t:=1) (a:=S.sl h x) (b:=S.sl k x)
    ⟨x,hx.1,hx.2.trans one,rfl,rfl,rfl⟩
  have uj := mul_nonneg ht h0.le
  have uh := mul_nonpos_of_nonneg_of_nonpos (nn h) hp
  have uk := mul_nonpos_of_nonneg_of_nonpos (nn k) hq
  linarith only [he,uj,uh,uk]

omit F in
theorem maximum (hx : S.OnLayer i t x) : J x ≤ J w := by
  obtain ⟨v,j,h,k,F⟩ := L.frame
  rcases le_total (J (S.step v h)) (J (S.step v j)) with hj|jh
  · rcases le_total (J (S.step v k)) (J (S.step v j)) with kj|jk
    · exact L.cap F hx hj kj
    exact L.cap F.rotate.rotate hx jk (hj.trans jk)
  rcases le_total (J (S.step v k)) (J (S.step v h)) with kh|hk
  · exact L.cap F.rotate hx kh jh
  exact L.cap F.rotate.rotate hx (jh.trans hk) hk

end LowChart

end Oda.Concrete.Smooth
