import P6

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LowEnd
open LowChart
variable {b : Bool} (L : S.LowEnd z i b w H P Q J)
include L

omit [Fintype I] in
theorem chart (one : S.D z i = 1) :
    S.LowChart i (if b then 1 else 0) (back z b w) (rev b H) (rev b P) (rev b Q) (rev b J) := by
  refine ⟨by cases b <;> simp,(zone_layer one b w).mp L.base,?_,?_,?_,?_,rev_unit b P Q L.unit,?_⟩
  · intro x hx he
    have h := sub_nonpos.mpr he
    rw [back_diff] at h
    have he := L.min _ ((layer_zone one b x).mp hx) (sub_nonpos.mp h)
    rw [←he,back_back]
  · obtain ⟨x,hx,hi,hq⟩ := L.left
    exact ⟨back z b x,(zone_layer one b x).mp hx,
      by rw [back_diff,back_back,hi],by rw [back_diff,back_back,hq]⟩
  · obtain ⟨x,hx,hi,hq⟩ := L.right
    exact ⟨back z b x,(zone_layer one b x).mp hx,
      by rw [back_diff,back_back,hi],by rw [back_diff,back_back,hq]⟩
  · intro x hx he
    rw [back_diff] at he
    rw [back_diff,back_diff]
    exact L.strip _ ((layer_zone one b x).mp hx) he
  · intro x hx he
    have h := sub_pos.mpr he
    rw [back_diff] at h
    rw [back_diff,back_diff]
    exact L.gain _ ((layer_zone one b x).mp hx) (sub_pos.mp h)

theorem maximum (one : S.D z i = 1) (hx : S.LowSite z i b x) : J x ≤ J w := by
  have h := sub_nonpos.mpr ((L.chart one).maximum ((zone_layer one b x).mp hx))
  rw [back_diff,back_back] at h
  exact sub_nonpos.mp h
end LowEnd

end Oda.Concrete.Smooth
