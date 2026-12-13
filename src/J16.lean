import J15

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def aligned (S : Smooth V I) (z : L4) (j : I) :=
  ∀ i, S.D z i = 3 → S.row i = S.row j ∨ S.row i = -S.row j

def caps (k : Fin 4) : ℝ := if k.val=0 then 1/3 else 2/9

theorem profile_one {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (o : (X →ₗ[ℝ] ℝ) → Prop) (g : X →ₗ[ℝ] ℝ) (w : (X →ₗ[ℝ] ℝ) → ℝ)
    (h₁ : ∀ f, o f → 3 ≤ w f)
    (h₂ : ∀ f, o f → f ≠ g → f ≠ -g → 9/2 ≤ w f) :
    Profile o w caps := by
  intro k
  by_cases h : k.val=0
  · rw [caps,if_pos h]
    exact uniform_profile (n:=4) (by norm_num) h₁ k
  rw [caps,if_neg h]
  let R := Submodule.span ℝ ({g} : Set (X →ₗ[ℝ] ℝ))
  have hh : Module.finrank ℝ R ≤ 1 := by
    have hx := finrank_range_le_card (R:=ℝ) (fun _ : Unit => g)
    simpa only [Set.range_const,Fintype.card_unit] using hx
  refine (Submodule.finrank_mono (show Submodule.span ℝ _ ≤ R from ?_)).trans
    (hh.trans (show 1 ≤ k.val by omega))
  apply Submodule.span_le.mpr
  rintro f ⟨hf,hf'⟩
  have hg : g ∈ R := Submodule.subset_span rfl
  by_cases he : f = g
  · exact he.symm ▸ hg
  by_cases he' : f = -g
  · rw [he'];exact R.neg_mem hg
  have hh' := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ) < 9/2)
    (h₂ f hf he he')
  linarith

end Oda.Concrete.Smooth

