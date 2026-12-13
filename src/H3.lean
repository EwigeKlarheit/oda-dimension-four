import H2

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (F : I → Row) (G : Finset I)

theorem small (h : P.bars F G)
    (e : ∀ i ∈ G, ∃ x, P.site x ∧ ∀ j ∈ G, j ≠ i → 0 ≤ (F j).s x) : G.card ≤ 4 := by
  classical
  let R := fun i : G => F i
  have H (i : G) : ∃ x, P.site x ∧ ∀ j : G, j ≠ i → 0 ≤ (R j).s x := by
    obtain ⟨x,hx,hh⟩ := e i i.property
    exact ⟨x,hx,fun j hn => hh j j.property (fun h => hn (Subtype.ext h))⟩
  choose p hp he using H
  let D := fun b : G → ℤ => (∀ i, 1 ≤ b i) ∧ ∀ x, P.site x → ∃ i, (R i).s x + b i ≤ 0
  have bound (b : G → ℤ) (hb : D b) (i : G) : b i ≤ -(R i).s (p i) := by
    obtain ⟨j,hj⟩ := hb.2 _ (hp i)
    by_cases h : j=i
    · subst j;omega
    have := he i j h
    have := hb.1 j
    omega
  obtain ⟨_,⟨b,hb,rfl⟩,hm⟩ := Int.exists_greatest_of_bdd
    (P:=fun t => ∃ b, D b ∧ ∑ i, b i = t)
    ⟨∑ i, -(R i).s (p i),by
      rintro _ ⟨b,hb,rfl⟩
      exact Finset.sum_le_sum (fun i _ => bound b hb i)⟩
    ⟨_,fun _ => 1,⟨fun _ => le_rfl, by
      intro x hx
      obtain ⟨j,hj,hv⟩ := h x hx
      exact ⟨⟨j,hj⟩,by change (F j).s x + 1 ≤ 0; omega⟩⟩,rfl⟩
  have contact (i : G) : ∃ x, P.site x ∧
      (∀ j, 0 ≤ (R j).s x + b j) ∧ ∀ j, j ≠ i → 0 < (R j).s x + b j := by
    let c := fun j => b j + if j=i then 1 else 0
    have hc : ¬ D c := by
      intro hc
      have ht := hm _ ⟨c,hc,rfl⟩
      simp [c,Finset.sum_add_distrib] at ht
    have hl : ∀ j, 1 ≤ c j := by intro j;unfold c;have := hb.1 j;split <;> omega
    obtain ⟨x,hx,h⟩ : ∃ x, P.site x ∧ ∀ j, 0 < (R j).s x + c j := by
      by_contra! hd;exact hc ⟨hl,hd⟩
    refine ⟨x,hx,fun j => ?_,fun j hj => ?_⟩
    · specialize h j;unfold c at h;split at h <;> omega
    simpa only [c,if_neg hj,add_zero] using h j
  choose w hw hw₁ hw₂ using contact
  have inj : Function.Injective (fun i => P.code (w i)) := by
    intro i j hij
    by_contra hne
    obtain ⟨x,hx,hh⟩ := P.pair_half (hw i) (hw j) hij
    obtain ⟨k,hk⟩ := hb.2 x hx
    have := hh (R k)
    have := hw₁ i k
    have := hw₁ j k
    by_cases hki : k=i
    · have := hw₂ j k (hki.trans_ne hne);omega
    have := hw₂ i k hki;omega
  simpa using Fintype.card_le_of_injective _ inj

end Pad

end Oda.Concrete.Planar

