import P161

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
theorem dropping (hw : S.LowSite z i β w) (h₀ : F.zi w=0)
    (hy : S.LowSite z i β y) (ht : F.zi y=1) (hl : 1≤F.yi y)
    (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hs : F.yi x≤0) :
    delta F.yi (F.zi x) w y x<0 ∧
      delta F.xi (F.zi x) w y x<m*delta F.yi (F.zi x) w y x := by
  have p := F.refl.rising A hw (by rw [(F.refl_val _).1,h₀])
    hy (by rw [(F.refl_val _).1,ht]) (by rw [(F.refl_val _).2.1];omega)
    hx (by rw [(F.refl_val _).1];exact hz) (by rw [(F.refl_val _).2.1];omega)
  unfold delta at p ⊢
  simp only [(F.refl_val _).1,(F.refl_val _).2.1,(F.refl_val _).2.2,h₀,ht] at p
  constructor <;> linarith only [p.1,p.2]

end Checker
end LastForty

end Oda.Concrete.Smooth
