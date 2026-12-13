import P151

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

def Low (z : L4) := ∀ x, S.LowSite z i β x → F.zi x<0 → 1≤F.yi x
def Ten (z : L4) := ∀ x, S.LowSite z i β x → 1<F.zi x → 1≤F.yi x
def Eleven (z : L4) := ∀ x, S.LowSite z i β x → 1<F.zi x → F.yi x≤0
def Fixed (z : L4) := F.Low z ∧ (F.Ten z ∨ F.Eleven z)

omit [Fintype I] in
theorem refl_full (E : F.Full z) : F.refl.Full z := by
  obtain ⟨⟨x,hx,hz,hy⟩,⟨y,hy',hz',ht⟩⟩ := E
  refine ⟨⟨y,hy',?_,?_⟩,x,hx,?_,?_⟩ <;>
    first | rw [(F.refl_val _).1]; assumption | rw [(F.refl_val _).2.1];omega

omit [Fintype I] in
theorem flip_full (E : F.Up z) : F.flipZ.Full z := by
  obtain ⟨⟨x,hx,hz,hy⟩,⟨y,hy',hz',ht⟩⟩ := E
  refine ⟨⟨x,hx,?_,?_⟩,y,hy',?_,?_⟩ <;>
    first | rw [(F.flipZ_val _).1];omega | rw [(F.flipZ_val _).2.1];assumption

omit [Fintype I] in
theorem refl_up (E : F.Up z) : F.refl.Up z := by
  obtain ⟨⟨x,hx,hz,hy⟩,⟨y,hy',hz',ht⟩⟩ := E
  refine ⟨⟨y,hy',?_,?_⟩,x,hx,?_,?_⟩ <;>
    first | rw [(F.refl_val _).1]; assumption | rw [(F.refl_val _).2.1];omega

omit [Fintype I] in
theorem choose_fixed (E : ¬F.Full z) (U : ¬F.Up z) : F.Fixed z ∨ F.refl.Fixed z := by
  have high : F.Ten z ∨ F.Eleven z := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := h
    unfold Ten at h₁
    unfold Eleven at h₂
    push Not at h₁ h₂
    obtain ⟨x,hx,hz,hy⟩ := h₁
    obtain ⟨y,hy',hz',ht⟩ := h₂
    exact U ⟨⟨x,hx,hz,by omega⟩,y,hy',hz',by omega⟩
  by_cases h : F.Low z
  · exact Or.inl ⟨h,high⟩
  unfold Low at h
  push Not at h
  obtain ⟨x,hx,hz,hy⟩ := h
  refine Or.inr ⟨?_,?_⟩
  · intro y h' h₁
    rw [(F.refl_val _).1] at h₁
    rw [(F.refl_val _).2.1]
    by_contra! hh
    exact E ⟨⟨x,hx,hz,by omega⟩,y,h',h₁,by omega⟩
  rcases high with t|t
  · right
    intro y h' h₁
    rw [(F.refl_val _).1] at h₁
    rw [(F.refl_val _).2.1]
    exact sub_nonpos.mpr (t _ h' h₁)
  left
  intro y h' h₁
  rw [(F.refl_val _).1] at h₁
  rw [(F.refl_val _).2.1]
  have := t _ h' h₁
  omega

end Checker
end LastForty

end Oda.Concrete.Smooth
