import P160

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Checker
variable (F : Checker S i B X β o e r s H P Q m)

open Diagonal
variable {y u : L4}
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem falling (hw : S.LowSite z i β w) (h₀ : F.zi w=0) (hl : F.yi w≤0)
    (hy : S.LowSite z i β y) (ht : F.zi y=1)
    (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hs : 1≤F.yi x) :
    0<delta F.yi (F.zi x) w y x ∧ delta F.xi (F.zi x) w y x<0 := by
  obtain ⟨f,g⟩ := F.interpolate A hx hz hs hy ht
  have p := F.part00 A hw h₀.le hl
  have h : 0≤1-F.zi x := by omega
  unfold delta
  constructor
  · linarith only [f,mul_nonpos_of_nonneg_of_nonpos h hl]
  linarith only [g,le_mul_of_one_le_right h p]

omit [Fintype I] in
theorem rising (hw : S.LowSite z i β w) (h₀ : F.zi w=0)
    (hy : S.LowSite z i β y) (ht : F.zi y=1) (hl : F.yi y≤0)
    (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hs : 1≤F.yi x) :
    0<delta F.yi (F.zi x) w y x ∧
      m*delta F.yi (F.zi x) w y x<delta F.xi (F.zi x) w y x := by
  have p := F.flipZ.falling A hy (by rw [(F.flipZ_val _).1,ht];decide)
    (by rw [(F.flipZ_val _).2.1];exact hl) hw (by rw [(F.flipZ_val _).1,h₀];decide)
    hx (by rw [(F.flipZ_val _).1];omega) (by rw [(F.flipZ_val _).2.1];exact hs)
  unfold delta at p ⊢
  simp only [(F.flipZ_val _).1,(F.flipZ_val _).2.1,(F.flipZ_val _).2.2] at p
  constructor <;> linarith only [p.1,p.2]

end Checker
end LastForty

end Oda.Concrete.Smooth
