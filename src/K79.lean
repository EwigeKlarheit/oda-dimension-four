import K78

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- Domination on a given face, including arbitrary retained rows. -/
theorem level_criterion {T:I→Prop} 
    (h₀ : ∃ v:V, S.level i v=0 ∧ ∀ j,T j → S.level j v=0)
    (hx : ∀ j, T j → S.sl j x=0) (hi : 0 ≤ S.sl i x)
    (h : ∀ v:V, S.level i v=0 → (∀ j,T j → S.level j v=0) →
      ∃ d,Site V 1 d ∧ S.sl i x ≤ S.sl i d ∧
        ∀ j, j≠i → S.level j v=0 → S.sl j d ≤ S.sl j x) : Site V 1 x := by
  apply (S.sl_iff _).mpr;intro g
  obtain ⟨u,hu,hu'⟩ := h₀
  obtain ⟨v,hv,hm⟩ := frozen_top (T:=fun j=> j=i ∨ T j)
    (S:=S) ⟨u,fun j hj=> hj.elim (by rintro rfl;assumption) (hu' j)⟩ (S.row g)
  have hv' := hv i (.inl rfl)
  have hv'' (j) (hj : T j) := hv j (.inr hj)
  obtain ⟨d,hd,hh,he⟩ := h _ hv' hv''
  have hp : S.deficit v (S.row g) d ≤ S.deficit v (S.row g) x ∨
      0 ≤ S.deficit v (S.row g) x := by
    have he' (j) (hj:S.level j v=0) (hne:j≠i) :
        0 ≤ S.speed v (S.row g) j * S.sl j x ∧
        S.speed v (S.row g) j * S.sl j d ≤ S.speed v (S.row g) j * S.sl j x := by
      have hd' := (S.sl_iff _).mp hd j
      have h' := he _ hne hj
      by_cases ha : T j
      · rw [hx _ ha] at h' ⊢
        rw [show S.sl j d =0 by omega];simp
      have hs := hm j (by simp [hne,ha])
      exact ⟨mul_nonneg hs (hd'.trans h'),mul_le_mul_of_nonneg_left h' hs⟩
    rcases le_total (S.speed v (S.row g) i) 0 with ha|ha
    · left;apply Finset.sum_le_sum;intro j _
      by_cases h' : S.level j v=0
      · by_cases heq : j=i
        · subst j;exact mul_le_mul_of_nonpos_left hh ha
        exact (he' _ h' heq).2
      rw [S.inactive _ h'];simp
    right;apply Finset.sum_nonneg;intro j _
    by_cases h' : S.level j v=0
    · by_cases heq : j=i
      · subst j;exact mul_nonneg ha hi
      exact (he' _ h' heq).1
    rw [S.inactive _ h',zero_mul]
  rw [S.deficit_eq,S.deficit_eq] at hp
  have := (S.sl_iff _).mp hd g
  have := S.on_vertex g v
  unfold sl at *;omega

end Oda.Concrete.Smooth

