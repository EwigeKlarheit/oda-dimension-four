import J27

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i : I} {v : V} {x : L4}

theorem dominate (S : Smooth V I) (p : L4 →+ ℤ)
    (ht : ∀ j, j ≠ i → 0 ≤ S.speed v p j)
    (hx : ∀ j, S.level j v = 0 → j ≠ i → 0 ≤ S.sl j x)
    (h : 0 ≤ S.sl i x)
    (d : L4) (hd : S.sl i x ≤ S.sl i d)
    (hm : ∀ j, S.level j v = 0 → j ≠ i → S.sl j d ≤ S.sl j x) :
    p x ≤ p v ∨ p x ≤ p d := by
  have he (a : L4) (j) (hj : S.level j v ≠ 0) : S.speed v p j * S.sl j a = 0 := by
    have := mt (S.live v p j) (mt (S.level_zero _ _).mpr hj)
    rw [not_not.mp this,zero_mul]
  rcases le_total 0 (S.speed v p i) with ha|ha
  · left
    suffices 0 ≤ S.deficit v p x by rw [S.deficit_eq] at this;omega
    apply Finset.sum_nonneg;intro j _
    by_cases hv : S.level j v = 0
    · by_cases h₁ : j = i
      · subst j;exact mul_nonneg ha h
      exact mul_nonneg (ht _ h₁) (hx _ hv h₁)
    exact (he _ _ hv).ge
  right
  suffices S.deficit v p d ≤ S.deficit v p x by rw [S.deficit_eq,S.deficit_eq] at this;omega
  apply Finset.sum_le_sum;intro j _
  by_cases hv : S.level j v = 0
  · by_cases h₁ : j = i
    · subst j;exact mul_le_mul_of_nonpos_left hd ha
    exact mul_le_mul_of_nonneg_left (hm _ hv h₁) (ht _ h₁)
  exact (he _ _ hv).trans_le (he _ _ hv).ge

def adjacent (S : Smooth V I) (i j : I) := S.meet i j ∧ j ≠ i

theorem low_criterion (h : S.sl i x = 1) (hx : ∀ j, S.adjacent i j → 0 ≤ S.sl j x) :
    Site V 1 x := by
  apply (S.sl_iff _).mpr;intro k
  obtain ⟨v,hi,ht⟩ := S.base_top i (S.row k)
  have hw : S.sl i (v.val + S.step v i) = 1 := by
    rw [S.sl_add,S.coeff_unit hi, show S.sl i v = 0 from hi];omega
  rcases S.dominate _ ht (fun j hj he => hx _ ⟨⟨v,hi,hj⟩,he⟩) (by omega) _
      (h.trans_le hw.ge) (fun j hj he => by
        rw [S.sl_add,S.coeff_zero hj he,sub_zero,show S.sl j v = 0 from hj]
        exact hx _ ⟨⟨v,hi,hj⟩,he⟩) with he|he
  · exact sub_nonneg.mpr (he.trans (S.on_vertex _ _))
  exact sub_nonneg.mpr (he.trans (sub_nonneg.mp ((S.sl_iff _).mp (S.unit_site v i) k)))

end Oda.Concrete.Smooth

