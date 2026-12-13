import K82

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem base_pair {R:I→Prop} (hm : S.meet i j) (hne : i≠j)
    (hi : S.sl i x=1) (hj : S.sl j x=1)
    (ha : ∀ g,S.brim i j g → 0≤S.sl g x ∧ (S.sl g x=0→R g))
    (hy : Site V 1 y) (hyi : S.sl i y=1) (hyj : S.sl j y=1)
    (hr : ∀ l, R l → S.sl l y=0) : Site V 1 x := by
  obtain ⟨u,hu,hv⟩ := hm
  apply chart_criterion (T:=fun l=>l=i ∨ l=j) (S:=S)
    ⟨u,fun l e=>e.elim (by rintro rfl;assumption) (by rintro rfl;assumption)⟩
  intro w hw
  have hwi := hw i (.inl rfl)
  have hwj := hw j (.inr rfl)
  obtain ⟨h,k,N⟩ := board_of hne hwi hwj
  obtain ⟨d,hd,h₁,h₂,h₃⟩ := N.rebase hy hyi hyj hr
  refine ⟨_,hd,?_⟩
  intro g hg
  by_cases h₄:g=i
  · subst g;rw [h₁,hi];simp
  by_cases h₅:g=j
  · subst g;rw [h₂,hj];simp
  obtain ⟨ha',ha''⟩ := ha _ ⟨h₄,h₅,w,hwi,hwj,hg⟩
  obtain ⟨hd',hd''⟩ := h₃ _ h₄ h₅ hg
  refine ⟨?_,by simp [h₄,h₅]⟩
  rcases ha'.eq_or_lt with e|e
  · rw [hd'' (ha'' e.symm)];exact ha'
  omega

end Oda.Concrete.Smooth

