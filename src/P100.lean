import P99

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
variable {δ : Bool} (p : F.Extreme δ)

def Vtop (x : L4) := (F.top p).exchange.W x

omit [Fintype I] in
theorem top_good (h : F.Vtop p x) :
    F.zi x=1 ∧ a+c≤F.xi x ∧ b+d≤F.yi x := by
  change (F.top p).zi x=0 ∧ (F.top p).yi x≤0 ∧ 1≤(F.top p).xi x at h
  have t := (F.top_coords p x).1
  have e : F.zi x=1 := by omega
  obtain ⟨f,g⟩ := F.inverse_coords p x
  rw [e] at f g
  refine ⟨e,?_,?_⟩
  · linarith only [f,le_mul_of_one_le_right (zero_le_one.trans F.det.A) h.2.2,
      mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.det.C) h.2.1]
  linarith only [g,le_mul_of_one_le_right (zero_le_one.trans F.det.B) h.2.2,
    mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.det.D) h.2.1]

omit [Fintype I] in
theorem top_bad (h : (F.top p).exchange.D x) :
    1≤F.zi x ∧ F.xi x≤0 ∧ F.yi x≤0 := by
  change (F.top p).zi x≤0 ∧ 1≤(F.top p).yi x ∧
    (F.top p).xi x≤(F.top p).zi x*(c+d-1) at h
  have t := (F.top_coords p x).1
  have e : 1≤F.zi x := by omega
  obtain ⟨f,g⟩ := F.inverse_coords p x
  have l := h.2.2
  rw [t] at l
  have hc := F.det.C
  have hd := F.det.D
  have n := sub_nonpos.mpr e
  have u := l.trans (mul_le_mul_of_nonpos_left (show c≤c+d-1 by omega) n)
  have v := l.trans (mul_le_mul_of_nonpos_left (show d≤c+d-1 by omega) n)
  have nn := u.trans (mul_nonpos_of_nonpos_of_nonneg n (zero_le_one.trans hc))
  have hs : F.zi x-(F.top p).yi x≤F.zi x-1 := by omega
  refine ⟨e,?_,?_⟩
  · linarith only [f,u,mul_le_mul_of_nonpos_right F.det.A nn,
      mul_le_mul_of_nonneg_left hs (zero_le_one.trans hc)]
  linarith only [g,v,mul_le_mul_of_nonpos_right F.det.B nn,n,
    mul_le_mul_of_nonneg_left hs (zero_le_one.trans hd)]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
