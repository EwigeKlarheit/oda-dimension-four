import K79

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- Height-two version in a lower face: only the side slacks that vanish
at the requested site constrain the extra reach sample. -/
theorem frozen_high {T R : I→Prop}
    (h₀ : ∃ v:V, S.level i v=0 ∧ ∀ j,T j → S.level j v=0)
    (hi : S.sl i x=2) (hx : ∀ j,T j → S.sl j x=0)
    (h : ∀ v:V, S.level i v=0 → (∀ j,T j → S.level j v=0) →
      ∀ j, j≠i → S.level j v=0 → 0≤S.sl j x ∧ (S.sl j x=0→R j))
    (hr : S.climb i R) : Site V 1 x := by
  apply level_criterion h₀ hx (by omega)
  intro v hv ht
  obtain ⟨d,hd,hh,he⟩ := S.climb_chart hv hr
  refine ⟨d,hd,hi.trans_le hh,?_⟩
  intro j hn hj
  obtain ⟨h₁,h₂⟩ := h v hv ht j hn hj
  obtain ⟨h₃,h₄⟩ := he j hn hj
  rcases h₁.eq_or_lt with h'|h'
  · rw [h₄ (h₂ h'.symm)];exact h₁
  omega

theorem frozen_low {T : I→Prop}
    (h₀ : ∃ v:V, S.level i v=0 ∧ ∀ j,T j → S.level j v=0)
    (hi : S.sl i x=1) (hx : ∀ j,T j → S.sl j x=0)
    (h : ∀ v:V, S.level i v=0 → (∀ j,T j → S.level j v=0) →
      ∀ j, j≠i → S.level j v=0 → 0≤S.sl j x) : Site V 1 x := by
  apply level_criterion h₀ hx (by omega)
  intro v hv ht
  refine ⟨_,S.unit_site v i,hi.trans_le (S.first_main hv).ge,?_⟩
  intro j hn hj
  exact (S.first_kept hj hn).trans_le (h v hv ht j hn hj)

end Oda.Concrete.Smooth

