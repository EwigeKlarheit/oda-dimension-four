import P5

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LowChart

def back (z : L4) (b : Bool) (x : L4) := if b then z-x else x
def rev (b : Bool) (H : L4 →+ ℤ) := if b then -H else H

variable {b : Bool}

theorem back_back (z : L4) (b : Bool) (x : L4) : back z b (back z b x) = x := by
  cases b <;> simp [back]

theorem back_diff (z : L4) (b : Bool) (H : L4 →+ ℤ) (x w : L4) :
    rev b H x - rev b H (back z b w) = H (back z b x) - H w := by
  cases b <;> simp [rev,back]
  omega

omit [Fintype I] in
theorem layer_zone (one : S.D z i = 1) (b : Bool) (x : L4) :
    S.OnLayer i (if b then 1 else 0) x ↔ S.Zone z i b (embed (back z b x)) := by
  cases b
  · simp [OnLayer, Zone, back, val_int, one_site, and_comm]
    exact fun _ => Iff.rfl
  change Site V 1 x ∧ S.sl i x = 1 ↔
    S.val (embed (z-x)) i = 0 ∧ embed z - embed (z-x) ∈ hull V
  rw [val_int,sl_sub,one,map_sub,sub_sub_cancel,one_site]
  simp only [Int.cast_eq_zero]
  constructor
  · rintro ⟨hx,he⟩; exact ⟨by omega,hx⟩
  rintro ⟨he,hx⟩; exact ⟨hx,by omega⟩

omit [Fintype I] in
theorem zone_layer (one : S.D z i = 1) (b : Bool) (x : L4) :
    S.Zone z i b (embed x) ↔ S.OnLayer i (if b then 1 else 0) (back z b x) := by
  rw [layer_zone one,back_back]

theorem rev_unit (b : Bool) (P Q : L4 →+ ℤ) {R : L4 →+ ℤ}
    (h : ∃ e : L4, R e = 0 ∧ P e + Q e = 1) :
    ∃ e : L4, R e = 0 ∧ rev b P e + rev b Q e = 1 := by
  obtain ⟨e,he,hr⟩ := h
  cases b
  · exact ⟨e,he,hr⟩
  exact ⟨-e,by simp [he],by simpa [rev]⟩

end LowChart

def LowSite (S : Smooth V I) (z : L4) (i : I) (b : Bool) (x : L4) :=
  S.Zone z i b (embed x)

structure LowEnd (S : Smooth V I) (z : L4) (i : I) (b : Bool)
    (w : L4) (H P Q J : L4 →+ ℤ) : Prop where
  base : S.LowSite z i b w
  min : ∀ x, S.LowSite z i b x → H x ≤ H w → x = w
  left : ∃ x, S.LowSite z i b x ∧ H x - H w = 1 ∧ Q x - Q w = 0
  right : ∃ x, S.LowSite z i b x ∧ H x - H w = 1 ∧ Q x - Q w = 1
  strip : ∀ x, S.LowSite z i b x → H x - H w = 1 →
    P x - P w + (Q x - Q w) = 0 ∧ P x - P w ≤ 0 ∧ Q x - Q w ≤ 1
  unit : ∃ e : L4, S.row i e = 0 ∧ P e + Q e = 1
  gain : ∀ x, S.LowSite z i b x → J w < J x → 0 < P x - P w ∧ 1 < Q x - Q w

end Oda.Concrete.Smooth
