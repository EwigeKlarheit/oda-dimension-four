import P165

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
theorem falling_cut (L : F.Low z)
    (hw : S.LowSite z i β w) (h₀ : F.W w)
    (hy : S.LowSite z i β y) (ht : F.zi y=1)
    (hx : S.LowSite z i β x) (hz : F.zi x≤0) (hs : ¬F.W x) :
    Diagonal.cut H Q w y w<Diagonal.cut H Q w y x ∧
    Diagonal.cut H P w y x<Diagonal.cut H P w y w := by
  have h := F.falling A hw h₀.1 h₀.2 hy ht hx hz (F.low_else L hx hz hs)
  have g := F.cut_val h₀.1 y x
  omega

omit [Fintype I] in
theorem dropping_cut (U : F.Eleven z)
    (hw : S.LowSite z i β w) (h₀ : F.W w)
    (hy : S.LowSite z i β y) (ht : F.Top1 y)
    (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hs : ¬F.Top1 x) :
    Diagonal.cut H Q w y x<Diagonal.cut H Q w y w ∧
    Diagonal.cut H P w y x+2≤Diagonal.cut H P w y w := by
  obtain ⟨l,k⟩ := F.dropping A hw h₀.1 hy ht.1 ht.2 hx hz (F.eleven_else U hx hz hs)
  have g := F.cut_val h₀.1 y x
  have := mul_neg_of_pos_of_neg (show 0<m from F.hm) l
  omega

omit [Fintype I] in
theorem rising_cut (U : F.Ten z)
    (hw : S.LowSite z i β w) (h₀ : F.W w)
    (hy : S.LowSite z i β y) (ht : F.Top0 y)
    (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hs : ¬F.Top0 x) :
    Diagonal.cut H Q w y w<Diagonal.cut H Q w y x ∧
    Diagonal.cut H P w y w<Diagonal.cut H P w y x := by
  obtain ⟨l,k⟩ := F.rising A hw h₀.1 hy ht.1 ht.2 hx hz (F.ten_else U hx hz hs)
  have g := F.cut_val h₀.1 y x
  have := mul_pos (show 0<m from F.hm) l
  omega

end Checker
end LastForty

end Oda.Concrete.Smooth
