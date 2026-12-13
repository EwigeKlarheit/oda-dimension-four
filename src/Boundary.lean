import Weak
import Slice

/-! Handle the entire boundary with no appeal to a lower-dimensional
normality theorem. Further zero-slack faces do not require induction. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Selling Oda.Parity.Selling.Realization OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

theorem support3 (z : L4) (hd : ∀ i, S.D z i = 0 ∨ 2 ≤ S.D z i)
    (f : R4 →ₗ[ℝ] ℝ) (hf : standard.oddOn z f) :
    ∃ x : R4, (∀ i, |S.normal i x| ≤ S.D z i) ∧ 3 ≤ f x := by
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  exact Wall.lens (fun u => Wall.endpoint3 (A := standard) (S.chart z) hd u hf)
    _ _ (S.chart z).feasible

theorem boundary (z : L4) (hz : Site V 2 z)
    (hd : ∀ i, S.D z i = 0 ∨ 2 ≤ S.D z i) (j : I) (hj : S.D z j = 0) :
    Split V z := by
  obtain ⟨L,hL⟩ := section_of_unit standard basis4 (S.dual _ _ (S.at_base j))
  have he : L.p z = 2 * S.height j := by
    rw [hL]
    exact (sub_eq_zero.mp hj).symm
  apply S.split_kernel L he hz
  intro f hf
  obtain ⟨x,hx,hf'⟩ := S.support3 z hd f hf
  refine ⟨x,?_,hx,hf'⟩
  rw [hL]
  have h := hx j
  rw [hj,Int.cast_zero] at h
  exact abs_nonpos_iff.mp h

/-- Only the labelled exterior mixed additions and the two interior
minimum-slack layers remain. Each obligation is logically necessary. -/
theorem idp_iff_three : IDP V ↔
    (∀ i, (S.facet i).chart.mixed) ∧ S.layer 2 ∧ S.layer 3 := by
  rw [S.idp_iff_shallow]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨h₁,?_,h₂,h₃⟩
  rintro z hz hn ⟨j,hj⟩
  by_cases hs : ∃ i, S.D z i = 1
  · obtain ⟨i,hi⟩ := hs
    exact (chart_mixed _).mp (h₁ i) z hz ((S.depth_one i z).mpr hi)
  push Not at hs
  exact S.boundary z hz (fun i => by have := hn i; have := hs i; omega) j hj

end Oda.Concrete.Smooth

