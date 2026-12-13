import Ledger

/-! Unique minimum doubled depth two, any width. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Selling Oda.Parity.Selling.Realization Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4}

namespace Unique
variable {S : Smooth V I} {j : I} {z : L4} (H : S.Unique z j)
include H
section Width
variable [Nonempty V] [Fintype (S.First j)] [Nonempty (S.First j)]

theorem kernel_width (f : R4 →ₗ[ℝ] ℝ) (hf : standard.oddOn z f) :
    ∃ x : R4, S.normal j x = 0 ∧ (∀ i, |S.normal i x| ≤ S.D z i) ∧ 3 ≤ f x := by
  let g := fun i : Option I => i.elim (S.normal j) S.normal
  let d := fun i : Option I => i.elim (0:ℝ) (fun i => (S.D z i:ℝ))
  have bound (v : S.First j) (i) : g i (S.Z z j v) ≤ d i := by
    cases i with
    | none => exact (H.Z_zero v).le
    | some i =>
      obtain ⟨w,hw⟩ := width_at (Y (V := V) z) (S.normal i)
      exact (S.Z_le v z (S.normal i)).trans (hw.ge.trans ((S.chart z).feasible w i))
  obtain ⟨x,hx,hh⟩ := lens (H.endpoint f hf) g d bound
  exact ⟨x,abs_nonpos_iff.mp (hx none),fun i => hx (some i),hh⟩

end Width

theorem split (hz : Site V 2 z) : Split V z := by
  classical
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  letI : Fintype (S.First j) := Fintype.ofFinite _
  obtain ⟨_,a,_⟩ := H.maximize 0
  letI : Nonempty (S.First j) := ⟨a⟩
  obtain ⟨L,hL⟩ := section_of_unit standard basis4 (S.dual _ _ (S.at_base j))
  have he : L.p z = 2 * (S.height j-1) := by
    rw [hL]
    have := H.low
    unfold D at this
    omega
  apply S.split_kernel L he hz
  rw [hL]
  exact H.kernel_width

end Unique

variable (S : Smooth V I)

def tied (z : L4) := ∃ i j, S.D z i = 2 ∧ S.D z j = 2 ∧ i ≠ j

def tied_wide_layer : Prop := ∀ z, Site V 2 z → (∀ i, 2 ≤ S.D z i) →
  S.tied z → S.wide z → Split V z

theorem idp_iff_tied : IDP V ↔
    (∀ i, (S.facet i).chart.mixed) ∧ S.tied_wide_layer ∧ S.layer 3 := by
  rw [S.idp_iff_narrow]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,?_,h₃⟩
    rintro z hz hd ⟨i,_,hi,_⟩ hw
    exact h₂ z hz hd ⟨i,hi⟩ hw
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨h₁,?_,h₃⟩
  rintro z hz hd ⟨j,hj⟩ hw
  by_cases ht : S.tied z
  · exact h₂ z hz hd ht hw
  have h : S.Unique z j := by
    refine ⟨⟨hd,hj⟩,?_⟩
    intro i hi
    have hne : S.D z i ≠ 2 := fun he => ht ⟨i,j,he,hj,hi⟩
    have := hd i
    omega
  exact h.split hz

end Oda.Concrete.Smooth
