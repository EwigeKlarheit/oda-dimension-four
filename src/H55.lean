import H54

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

variable [Fintype I] (W U : S.Walls z)

theorem prescribed (hs : W.pair U) (hd : ∀ i, 3 ≤ S.D z i) :
    ∃ x, Site V 1 x ∧ Site V 1 (z-x) ∧ W.p x = S.height W.a - 1 ∧ U.p x = S.height U.a - 1 := by
  obtain ⟨⟨B⟩,⟨A⟩⟩ := W.both U hs hd
  obtain ⟨T,G⟩ := Over.get_cut B hs
  exact Over.lift_if A B hs hd G (Over.secure A B hs G)

end Oda.Concrete.Smooth.Walls

namespace Oda.Concrete.Smooth
open OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} (S : Smooth V I)

def paired (z : L4) : Prop := ∃ W U : S.Walls z, W.pair U

theorem paired_split [Fintype I] (hd : ∀ i, 3 ≤ S.D z i) (h : S.paired z) : Split V z := by
  obtain ⟨W,U,h⟩ := h
  obtain ⟨x,hx,hy,_⟩ := W.prescribed U h hd
  exact ⟨x,z-x,hx,hy,by abel⟩

def lowrank : Prop :=
  ∀ z, Site V 2 z → (∀ i, 3 ≤ S.D z i) → (∃ i, S.D z i = 3) → ¬S.paired z → Split V z

theorem idp_iff_lowrank [Fintype I] : IDP V ↔ (∀ i, (S.facet i).chart.mixed) ∧ S.lowrank := by
  rw [S.idp_iff_two]
  constructor
  · exact fun h => ⟨h.1,fun x hx hd he _ => h.2 x hx hd he⟩
  intro h
  refine ⟨h.1,?_⟩
  intro x hx hd he
  by_cases ht : S.paired x
  · exact S.paired_split hd ht
  exact h.2 x hx hd he ht

end Oda.Concrete.Smooth
