import J89

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
theorem label_split (hd : ∀ j, 3 ≤ S.D z j) (hh : S.hasLabel z) : Split V z := by
  classical
  obtain ⟨i,b,T,L⟩ := hh
  by_cases hb : 2 ≤ b
  · exact label_big hd L hb
  have := L.coeff
  have h : b=1 := by omega
  subst b
  have := L.lower;have := L.bound
  rcases (show T.card=2 ∨ T.card=3 ∨ T.card=4 by omega) with ht|ht|ht
  · obtain ⟨j,l,hjl,he⟩ := Finset.card_eq_two.mp ht
    subst T
    exact (show S.Twin z i j l 1 from ⟨L,hjl,hd⟩).four_thin
  · exact L.cardinal_three ht hd
  exact L.cardinal_four hd ht

theorem forced_meet (hd : ∀ j, 3 ≤ S.D z j) (hn : ¬ Split V z)
    (hi : S.D z i=3) (hj : S.D z j=3) (he : i≠j) (ho : S.row i≠-S.row j) :
    S.meet i j := by
  by_contra hm
  exact hn (label_split hd (disjoint_label hd hi hj he ho hm))

def lastInside (S : Smooth V I) :=
  ∀ z, Site V 2 z → (∀ i, 3 ≤ S.D z i) → ¬S.paired z → ¬S.hasLabel z →
    (∀ i j, S.D z i=3 → S.D z j=3 → i≠j → S.row i≠-S.row j → S.meet i j) →
    S.incident z → Split V z

theorem idp_iff_incident (S : Smooth V I) :
    IDP V ↔ (∀ i, (S.facet i).chart.mixed) ∧ S.lastInside := by
  rw [S.idp_iff_difficult]
  constructor
  · refine fun h => ⟨h.1,fun z hz hd hn _ _ hi => ?_⟩
    have ht := hi
    obtain ⟨i,j,h₁,_⟩ := ht
    exact h.2 z hz hd ⟨i,h₁⟩ hn (.inr hi)
  intro h
  refine ⟨h.1,?_⟩
  intro z hz hd he hn hl
  by_contra ha
  have hx : ¬ S.hasLabel z := fun l => ha (label_split hd l)
  exact ha (h.2 _ hz hd hn hx (fun _ _ hi hj => forced_meet hd ha hi hj) (hl.resolve_left hx))

end Oda.Concrete.Smooth

