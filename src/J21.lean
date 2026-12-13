import J20

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def incident (S : Smooth V I) (z : L4) := ∃ i j, S.D z i = 3 ∧ S.D z j = 3 ∧
  S.row i ≠ S.row j ∧ S.row i ≠ -S.row j ∧ S.meet i j

theorem residual (hd : ∀ i, 3 ≤ S.D z i) (h : ∃ j, S.D z j = 3) (hm : ¬Split V z) :
    ¬S.paired z ∧ (S.hasLabel z ∨ S.incident z) := by
  refine ⟨fun hp => hm (S.paired_split hd hp),?_⟩
  by_cases ht : S.hasLabel z
  · exact .inl ht
  obtain ⟨j,hj⟩ := h
  have hn : ¬S.aligned z j := fun h => hm (aligned_split hd (fun h' => ht (correction_label h')) h)
  unfold aligned at hn;push Not at hn
  obtain ⟨i,hi,he,ho⟩ := hn
  exact .inr ⟨i,j,hi,hj,he,ho,by
    by_contra h'
    exact ht (disjoint_label hd hi hj (by rintro rfl;contradiction) ho h')⟩

def difficult (S : Smooth V I) := ∀ z, Site V 2 z → (∀ i, 3 ≤ S.D z i) →
    (∃ i, S.D z i = 3) → ¬S.paired z → S.hasLabel z ∨ S.incident z → Split V z

theorem idp_iff_difficult (S : Smooth V I) :
    IDP V ↔ (∀ i, (S.facet i).chart.mixed) ∧ S.difficult := by
  rw [S.idp_iff_lowrank]
  constructor
  · exact fun h => ⟨h.1, fun z hz hd he hn _ => h.2 z hz hd he hn⟩
  intro h
  refine ⟨h.1,?_⟩
  intro z hz hd he hn
  by_contra hm
  exact hm (h.2 _ hz hd he hn (residual hd he hm).2)

end Oda.Concrete.Smooth

