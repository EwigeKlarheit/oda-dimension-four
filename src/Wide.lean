import Narrow

/-! Isolate the remaining minimum-two obstruction: every minimum row
would have to have a vertex at height at least three. In particular,
opposite minimum facets cannot survive. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Selling Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

theorem high (z : L4) (hd : ∀ i, 2 ≤ S.D z i) (j : I) (hj : S.D z j = 2) :
    ∃ v, 2 ≤ S.level j v := by
  let s := embed (S.step (S.base j) j)
  obtain ⟨δ,hδ,h⟩ := advance (fun i => (S.D z i:ℝ)) (fun i => S.normal i s)
    (fun i => by dsimp; exact_mod_cast (show 0 ≤ S.D z i by have := hd i; omega))
    (by
      intro i hi
      dsimp at hi
      have he : S.D z i = 0 := by exact_mod_cast hi
      have := hd i; omega)
  have hh : δ • s ∈ convexHull ℝ (Set.range (Y (V := V) z)) := (S.chart z).covered _ (by
    intro i
    rw [map_smul,smul_eq_mul]
    exact h i)
  by_contra! hx
  have hy : Set.range (Y (V := V) z) ⊆ S.normal j ⁻¹' Set.Ici 0 := by
    rintro _ ⟨v,rfl⟩
    change 0 ≤ S.normal j (Y z v)
    simp only [normal,Y,doubled,map_add,map_sub,extend_at]
    have hv := hx v
    unfold level at hv; unfold D at hj
    exact_mod_cast (show 0 ≤ S.row j v + S.row j v - S.row j z by omega)
  have ht : 0 ≤ S.normal j (δ • s) :=
    convexHull_min hy ((convex_Ici 0).linear_preimage (S.normal j)) hh
  rw [map_smul,smul_eq_mul,show S.normal j s = -1 from S.at_step _ _ (S.at_base j)] at ht
  linarith

theorem split_small (z : L4) (hz : Site V 2 z) (hd : ∀ i, 2 ≤ S.D z i)
    (j : I) (hj : S.D z j = 2) (hb : ∀ v, S.level j v ≤ 2) : Split V z := by
  obtain ⟨v,hv⟩ := S.high z hd j hj
  have H : S.Band z j := ⟨hd,hj,hb,v,le_antisymm (hb v) hv⟩
  exact H.split hz

theorem split_opposite (z : L4) (hz : Site V 2 z) (hd : ∀ i, 2 ≤ S.D z i)
    (i j : I) (hi : S.D z i = 2) (hj : S.D z j = 2) (ho : S.row i = -S.row j) :
    Split V z := by
  apply S.split_small z hz hd j hj
  intro v
  have hv := S.on_vertex i v
  unfold D at hi hj
  rw [ho,AddMonoidHom.neg_apply] at hi hv
  unfold level
  omega

def wide (z : L4) := ∀ j, S.D z j = 2 → ∃ v, 3 ≤ S.level j v
def wide_layer : Prop := ∀ z, Site V 2 z → (∀ i, 2 ≤ S.D z i) →
  (∃ i, S.D z i = 2) → S.wide z → Split V z

theorem idp_iff_narrow : IDP V ↔
    (∀ i, (S.facet i).chart.mixed) ∧ S.wide_layer ∧ S.layer 3 := by
  rw [S.idp_iff_three]
  constructor
  · exact fun h => ⟨h.1,fun z hz hd he _ => h.2.1 z hz hd he,h.2.2⟩
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨h₁,?_,h₃⟩
  intro z hz hd he
  by_cases hw : S.wide z
  · exact h₂ z hz hd he hw
  unfold wide at hw
  push Not at hw
  obtain ⟨j,hj,hb⟩ := hw
  exact S.split_small z hz hd j hj (fun v => by have := hb v; omega)

end Oda.Concrete.Smooth
