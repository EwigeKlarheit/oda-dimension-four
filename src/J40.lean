import J39

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def twoEnds (S : Smooth V I) (z : L4) :=
  ∃ i b T, S.Label z i b T ∧ T.card = 2

theorem ribbon_split (hd : ∀ i, 3 ≤ S.D z i) (h : S.hasLabel z) (hn : ¬ S.twoEnds z) :
    Split V z := by
  obtain ⟨i,b,T,L⟩ := h
  have := L.lower;have := L.bound
  rcases (show T.card=2 ∨ T.card=3 ∨ T.card=4 by omega) with ht|ht|ht
  · exact (hn ⟨i,b,T,L,ht⟩).elim
  · exact L.cardinal_three ht hd
  exact L.cardinal_four hd ht

def thinTask (S : Smooth V I) := ∀ z, Site V 2 z → (∀ i, 3 ≤ S.D z i) →
    (∃ i, S.D z i = 3) → ¬S.paired z → S.twoEnds z ∨ S.incident z → Split V z

theorem idp_iff_thin (S : Smooth V I) :
    IDP V ↔ (∀ i, (S.facet i).chart.mixed) ∧ S.thinTask := by
  rw [S.idp_iff_difficult]
  constructor
  · refine fun h => ⟨h.1,fun z hz hd he hn ht => h.2 z hz hd he hn ?_⟩
    rcases ht with ⟨i,b,T,L,_⟩|hh
    · exact .inl ⟨i,b,T,L⟩
    exact .inr hh
  intro h
  refine ⟨h.1,?_⟩
  intro z hz hd he hn ht
  by_cases hw : S.twoEnds z
  · exact h.2 _ hz hd he hn (.inl hw)
  rcases ht with hh|hh
  · exact ribbon_split hd hh hw
  exact h.2 _ hz hd he hn (.inr hh)

end Oda.Concrete.Smooth

