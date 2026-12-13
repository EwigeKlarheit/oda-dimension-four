import P150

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

def Full (z : L4) :=
  (∃ x, S.LowSite z i β x ∧ F.zi x<0 ∧ F.yi x≤0) ∧
  (∃ x, S.LowSite z i β x ∧ F.zi x<0 ∧ 1≤F.yi x)
def Up (z : L4) :=
  (∃ x, S.LowSite z i β x ∧ 1<F.zi x ∧ F.yi x≤0) ∧
  (∃ x, S.LowSite z i β x ∧ 1<F.zi x ∧ 1≤F.yi x)

variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem compare {a b : ℝ} (E : F.Full z) (L : F.Law z a b) : a<b := by
  obtain ⟨p,q,M⟩ := F.refl.lo_test A
  have hm : (1:ℝ)≤m := by exact_mod_cast F.hm
  have hp : 1+a ≤ (m:ℝ)+p+a := by linarith only [M.ha,hm]
  have aux (x : L4) (hx : S.LowSite z i β x) (hz : F.zi x<0) :
      a < q+(b-q)*F.yi x := by
    have hh := mul_le_mul_of_nonpos_left
      (show (F.zi x:ℝ)≤ -1 by exact_mod_cast (show F.zi x≤ -1 by omega))
      (show -(m+p+a)≤0 by linarith only [hp,L.ha])
    linarith only [L.test _ hx,F.upper M hx,hh,hp]
  rcases le_or_gt b q with h|h
  · obtain ⟨x,hx,hz,hy⟩ := E.2
    have h₁ := mul_le_mul_of_nonpos_left (show (1:ℝ)≤F.yi x by exact_mod_cast hy)
      (sub_nonpos.mpr h)
    linarith only [aux x hx hz,h₁]
  obtain ⟨x,hx,hz,hy⟩ := E.1
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
    (show (F.yi x:ℝ)≤0 by exact_mod_cast hy)
  linarith only [aux x hx hz,h₁,h]

omit [Fintype I] in
theorem clash (E : F.Full z) (D : F.exchange.Full z) : False := by
  obtain ⟨a,b,L⟩ := F.lo_test A
  exact not_lt_of_ge (F.compare A E L).le (F.exchange.compare A D (F.symmetric L))

end Checker
end LastForty

end Oda.Concrete.Smooth
