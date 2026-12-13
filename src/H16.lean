import H15

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

def regular := ∀ p, P.body B p → ∀ i j, (B i).r p = 0 → (B j).r p = 0 →
  ∀ d ∈ P.axis, extend (B i).n d ≠ 0 →
  ∀ e ∈ P.axis, extend (B i).n e = 0 → extend (B j).n e ≠ 0 →
    ∀ a b : ℤ, ∃ v : L4, embed v ∈ P.axis ∧ (B i).n v = a ∧ (B j).n v = b

def free := ∀ i, ∃ p, P.on p ∧ (B i).r p < 0 ∧ ∀ j, j ≠ i → 0 ≤ (B j).r p

def broad := ∃ p, P.on p ∧ ∀ i, 0 < (B i).r p

def exactSub (T : Finset I) := ∀ p, P.on p → (∀ i ∈ T, 0 ≤ (B i).r p) → P.body B p

theorem minimal [Fintype I] :
    ∃ T : Finset I, P.exactSub B T ∧ P.free (fun i : T => B i) := by
  classical
  let G := Finset.univ.powerset.filter (P.exactSub B)
  have hn : G.Nonempty := by
    refine ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),?_⟩⟩
    exact fun _ hp h => ⟨hp,fun i => h i (Finset.mem_univ _)⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_min_image G Finset.card hn
  have ht := (Finset.mem_filter.mp hT).2
  refine ⟨T,ht,?_⟩
  intro i
  by_contra! h
  have he : P.exactSub B (T.erase i.val) := by
    intro p hp hq
    refine ht _ hp ?_
    intro j hj
    by_cases he : j=i.val
    · subst j
      by_contra! hu
      obtain ⟨k,hn,hk⟩ := h p hp hu
      exact hk.not_ge (hq _ (Finset.mem_erase.mpr ⟨fun h' => hn (Subtype.ext h'),k.property⟩))
    exact hq _ (Finset.mem_erase.mpr ⟨he,hj⟩)
  exact (Finset.card_erase_lt_of_mem i.property).not_ge (hm _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),he⟩))

theorem bounded_cut (hb : P.bounded B) (hp : P.broad B)
    {T : Finset I} (ht : P.exactSub B T) : P.bounded (fun i : T => B i) := by
  obtain ⟨p,hp,hs⟩ := hp
  intro d hd hn
  obtain ⟨i,hi⟩ := hb d hd hn
  let t := ((B i).r p+1) / -extend (B i).n d
  have ht' : 0 ≤ t := div_nonneg (by linarith [hs i]) (neg_nonneg.mpr hi.le)
  by_contra! h
  have hu : ∀ j ∈ T, 0 ≤ (B j).r (p+t • d) := by
    intro j hj
    rw [Row.along]
    exact add_nonneg (hs j).le (mul_nonneg ht' (h ⟨j,hj⟩))
  have := (ht _ (P.add_axis hp (P.axis.smul_mem _ hd)) hu).2 i
  rw [Row.along] at this
  have ht'' : t * -extend (B i).n d = (B i).r p+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hi.ne)
  linarith

end Pad

end Oda.Concrete.Planar

