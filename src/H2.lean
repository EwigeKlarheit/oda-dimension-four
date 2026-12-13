import H1

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (F : I → Row) (G : Finset I)

def bars := ∀ x, P.site x → ∃ i ∈ G, (F i).s x < 0

def seen (i : I) := ∃ p, P.on p ∧ (∀ j ∈ G, 0 ≤ (F j).r p) ∧ (F i).r p = 0

theorem trim (hb : P.bars F G) {p : R4} (hp : P.on p)
    (hf : ∀ i ∈ G, 0 ≤ (F i).r p) [DecidablePred (P.seen F G)] :
    P.bars F (G.filter (P.seen F G)) := by
  intro x hx
  by_contra! h
  obtain ⟨j,hj,hxj⟩ := hb x hx
  obtain ⟨t,_,ht',ht,i,hi,hi',he⟩ := Oda.Diagonal.Press.crossing G
    (fun i => (F i).r p) (fun i => -extend (F i).n (embed x-p)) 0 1 (by norm_num)
    (fun i hi => by simpa using hf i hi)
    (by
      intro i hi ha
      rw [zero_mul]
      refine (hf i hi).lt_of_ne (fun he => ?_)
      have h' := h i (Finset.mem_filter.mpr ⟨hi,p,hp,hf,he.symm⟩)
      simp only [Row.diff_real,Row.at_int] at ha
      have h'' : (0:ℝ) ≤ (F i).s x := by exact_mod_cast h'
      linarith)
    ⟨j,hj,by
      simp only [Row.diff_real,Row.at_int]
      have h' : ((F j).s x:ℝ) < 0 := by exact_mod_cast hxj
      linarith⟩
  have hs : P.seen F G i := by
    refine ⟨_,P.add_axis hp (P.axis.smul_mem t (P.diff hx hp)),?_,?_⟩
    · intro l hl
      rw [Row.along];linarith [ht l hl]
    rw [Row.along];linarith
  have h' : (0:ℝ) ≤ (F i).s x := by exact_mod_cast h i (Finset.mem_filter.mpr ⟨hi,hs⟩)
  have ha : 0 < -extend (F i).n (embed x-p) := hi'
  simp only [Row.diff_real,Row.at_int] at ha he
  nlinarith

theorem core (h : P.bars F G) :
    ∃ T ⊆ G, P.bars F T ∧ ∀ i ∈ T, ∃ x, P.site x ∧ ∀ j ∈ T, j ≠ i → 0 ≤ (F j).s x := by
  classical
  let S := G.powerset.filter (P.bars F)
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image S Finset.card
    ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩⟩
  obtain ⟨hs,hh⟩ := Finset.mem_filter.mp hT
  refine ⟨T,Finset.mem_powerset.mp hs,hh,?_⟩
  intro i hi
  by_contra! he
  have hb : P.bars F (T.erase i) := by
    intro x hx
    obtain ⟨j,hj,hne,hv⟩ := he x hx
    exact ⟨j,Finset.mem_erase.mpr ⟨hne,hj⟩,hv⟩
  exact (Finset.card_erase_lt_of_mem hi).not_ge (hmin _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hs)),hb⟩))

end Pad

end Oda.Concrete.Planar

