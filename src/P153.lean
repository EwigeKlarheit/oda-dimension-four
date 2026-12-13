import P152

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

variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem clash_cross (D : F.Full z) (E : F.exchange.Up z) : False := by
  apply F.refl.clash A (F.refl_full D)
  obtain ⟨⟨x,hx,hz,ht⟩,⟨u,hu,hn,hv⟩⟩ := E
  change 1<F.yi x at hz
  change 1<F.yi u at hn
  change F.zi x≤0 at ht
  change 1≤F.zi u at hv
  unfold Full
  change (∃x,S.LowSite z i β x ∧ F.refl.yi x<0 ∧ F.refl.zi x≤0) ∧
    (∃x,S.LowSite z i β x ∧ F.refl.yi x<0 ∧ 1≤F.refl.zi x)
  refine ⟨⟨x,hx,?_,?_⟩,u,hu,?_,?_⟩ <;>
    first | rw [(F.refl_val _).1];assumption | rw [(F.refl_val _).2.1];omega

omit [Fintype I] in
theorem clash_high (D : F.Up z) (E : F.exchange.Up z) : False := by
  apply F.flipZ.clash_cross A (F.flip_full D)
  obtain ⟨⟨x,hx,hz,ht⟩,⟨u,hu,hn,hv⟩⟩ := E
  change 1<F.yi x at hz
  change 1<F.yi u at hn
  change F.zi x≤0 at ht
  change 1≤F.zi u at hv
  unfold Up
  change (∃x,S.LowSite z i β x ∧ 1<F.flipZ.yi x ∧ F.flipZ.zi x≤0) ∧
    (∃x,S.LowSite z i β x ∧ 1<F.flipZ.yi x ∧ 1≤F.flipZ.zi x)
  refine ⟨⟨u,hu,?_,?_⟩,x,hx,?_,?_⟩ <;>
    first | rw [(F.flipZ_val _).2.1];assumption | rw [(F.flipZ_val _).1];omega

omit [Fintype I] in
theorem choice :
    F.Fixed z ∨ F.refl.Fixed z ∨ F.exchange.Fixed z ∨ F.exchange.refl.Fixed z := by
  have aux : (¬F.Full z ∧ ¬F.Up z) ∨ (¬F.exchange.Full z ∧ ¬F.exchange.Up z) := by
    by_cases h : F.Full z
    · exact Or.inr ⟨F.clash A h,F.clash_cross A h⟩
    by_cases u : F.Up z
    · right
      exact ⟨fun l => F.exchange.clash_cross A l u,F.clash_high A u⟩
    exact Or.inl ⟨h,u⟩
  rcases aux with ⟨h,u⟩|⟨h,u⟩
  · exact (F.choose_fixed h u).imp_right Or.inl
  exact Or.inr (Or.inr (F.exchange.choose_fixed h u))

end Checker
end LastForty

end Oda.Concrete.Smooth
