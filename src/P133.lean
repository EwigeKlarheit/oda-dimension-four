import P132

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

omit [Fintype I] in
theorem unfold_val (u v l : ℝ) (x : L4) :
    F.val u v l x =
      (u*a-v*b)*(F.top p).xi x+(u*c-v*d)*(1-((F.top p).yi x:ℝ))+
      (u*c-v*d+v*(b+(d:ℝ))+l)*((F.zi x:ℝ)-1)+v*(b+(d:ℝ)-1)+l := by
  obtain ⟨g,h⟩ := F.inverse_coords p x
  unfold val Yv
  rw [g,h];push_cast;ring

omit [Fintype I] in
theorem top_weight {u v l : ℝ} {y : L4}
    (h : F.Vtop p y) (h₁ : 0<u*a-v*b) (h₂ : 0≤u*c-v*d)
    (hx : F.val u v l y≤F.val u v l x) :
    u*a-v*b ≤ (u*a-v*b)*(F.top p).xi x-(u*c-v*d)*(F.top p).yi x+
      (u*c-v*d+v*(b+(d:ℝ))+l)*((F.zi x:ℝ)-1) := by
  rw [F.unfold_val p,F.unfold_val p,(F.top_good p h).1,Int.cast_one] at hx
  change (F.top p).zi y=0 ∧ (F.top p).yi y≤0 ∧ 1≤(F.top p).xi y at h
  have g : (1:ℝ)≤(F.top p).xi y := by exact_mod_cast h.2.2
  linarith only [hx,le_mul_of_one_le_right h₁.le g,
    mul_nonpos_of_nonneg_of_nonpos h₂ (Int.cast_nonpos.mpr h.2.1)]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
