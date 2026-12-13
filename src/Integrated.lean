import Smooth

/-! Assemble the exterior equivalence, the deep splitting theorem, and
the archived XII all-degrees proof, on their original definitions.
Small-depth cases are explicit obligations, never assumed as facts. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} (S : Smooth V I)

def base (i : I) : V := (S.touches i).choose

theorem at_base (i : I) : S.row i (S.base i) = S.height i :=
  (S.touches i).choose_spec

def facet (i : I) : Support V where
  o := S.base i
  g := S.edge (S.base i) i
  t := -S.normal i
  origin := vertex _
  unit := by
    change -extend (S.row i) (embed _) = 1
    rw [extend_at,S.dual _ i (S.at_base i)]
    simp
  integral := by
    intro x
    refine ⟨-S.row i x,?_⟩
    change -extend (S.row i) (embed x) = _
    rw [extend_at,Int.cast_neg]
  lower := by
    intro x hx
    have hu : extend (S.row i) (embed x) ≤ S.height i :=
      (S.exact_hull _).mp (vertex ⟨x,hx⟩) i
    change -extend (S.row i) (embed _) ≤ -extend (S.row i) (embed x)
    rw [extend_at,S.at_base]
    exact neg_le_neg hu

theorem depth_one (i : I) (z : L4) : onFirst (S.facet i) z ↔ S.D z i = 1 := by
  change -extend (S.row i) (embed z - (embed (S.base i) + embed (S.base i))) = 1 ↔ _
  rw [map_sub,map_add,extend_at,extend_at,S.at_base,D]
  norm_cast
  omega

theorem nonnegative (z : L4) (hz : Site V 2 z) (i : I) : 0 ≤ S.D z i := by
  obtain ⟨x,hx,hz⟩ := hz
  have hu := (S.exact_hull _).mp hx i
  have hh := congrArg (extend (S.row i)) hz
  change extend (S.row i) (((2:ℕ):ℝ) • x) = extend (S.row i) (embed z) at hh
  rw [map_smul,smul_eq_mul,extend_at] at hh
  norm_num at hh
  have hi : (S.row i z:ℝ) ≤ 2*(S.height i:ℝ) := by linarith
  exact sub_nonneg.mpr (by exact_mod_cast hi : S.row i z ≤ 2*S.height i)

def layer (a : ℤ) : Prop :=
  ∀ z, Site V 2 z → (∀ i, a ≤ S.D z i) → (∃ i, S.D z i = a) → Split V z

theorem idp_iff_shallow [Fintype I] : IDP V ↔
    (∀ i, (S.facet i).chart.mixed) ∧ S.layer 0 ∧ S.layer 2 ∧ S.layer 3 := by
  constructor
  · intro h
    have hn := two_of_idp h
    exact ⟨fun i => (chart_mixed _).mpr (fun z hz _ => hn z hz),
      fun z hz _ _ => hn z hz,fun z hz _ _ => hn z hz,fun z hz _ _ => hn z hz⟩
  rintro ⟨h₁,h₀,h₂,h₃⟩
  apply OdaXII.idp_of_twoNormal V
  intro z hz
  have hn := S.nonnegative z hz
  by_cases h₀' : ∃ i, S.D z i = 0
  · exact h₀ z hz hn h₀'
  by_cases h₁' : ∃ i, S.D z i = 1
  · obtain ⟨i,hi⟩ := h₁'
    exact (chart_mixed _).mp (h₁ i) z hz ((S.depth_one i z).mpr hi)
  push Not at h₀' h₁'
  have g₂ : ∀ i, 2 ≤ S.D z i := fun i => by
    have := hn i; have := h₀' i; have := h₁' i; omega
  by_cases h₂' : ∃ i, S.D z i = 2
  · exact h₂ z hz g₂ h₂'
  push Not at h₂'
  have g₃ : ∀ i, 3 ≤ S.D z i := fun i => by
    have := g₂ i; have := h₂' i; omega
  by_cases h₃' : ∃ i, S.D z i = 3
  · exact h₃ z hz g₃ h₃'
  push Not at h₃'
  exact S.deep z (fun i => by have := g₃ i; have := h₃' i; omega)

end Oda.Concrete.Smooth

