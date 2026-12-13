import H8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (A : I → Row)

def bounded := ∀ d ∈ P.axis, d ≠ 0 → ∃ i, extend (A i).n d < 0

def guard (i : I) (e : L4) :=
  ∀ j, (A j).n e < 0 → ∃ k, (A k).n e = -1 ∧
    ∀ d ∈ P.axis, 0 ≤ extend (A i).n d → 0 ≤ extend (A j).n d → 0 ≤ extend (A k).n d

def fan := ∀ i, ∃ r e : L4, embed r ∈ P.axis ∧ (A i).n r ≠ 0 ∧
    embed e ∈ P.axis ∧ (A i).n e = 0 ∧ e ≠ 0 ∧
    P.guard A i e ∧ P.guard A i (-e)

def pinned := ∀ i, ∃ x, P.holds A x ∧ (A i).s x = 0

theorem e_ne {e : L4} (he : e ≠ 0) : embed e ≠ 0 := by
  intro h
  apply he;ext i
  have h₁ : (e i:ℝ) = 0 := congrFun h i
  exact_mod_cast h₁

theorem hit [Fintype I] (hb : P.bounded A) {d p : R4} (hd : d ∈ P.axis) (hne : d ≠ 0)
    (hp : P.body A p) :
    ∃ (s : ℝ) (j : I), 0 ≤ s ∧ P.body A (p+s • d) ∧
      extend (A j).n d < 0 ∧ (A j).r (p+s • d) = 0 := by
  classical
  let T := Finset.univ.filter (fun i => extend (A i).n d < 0)
  let q := fun i => (A i).r p / -extend (A i).n d
  obtain ⟨k,hk⟩ := hb d hd hne
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image T q
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩
  have hjn := (Finset.mem_filter.mp hj).2
  have hq : 0 ≤ q j := div_nonneg (hp.2 _) (neg_nonneg.mpr hjn.le)
  refine ⟨q j,j,hq,⟨P.add_axis hp.1 (P.axis.smul_mem _ hd),?_⟩,hjn,?_⟩
  · intro i
    rw [Row.along]
    by_cases hi : extend (A i).n d < 0
    · have := (le_div_iff₀ (neg_pos.mpr hi)).mp
        (hj' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      linarith
    exact add_nonneg (hp.2 i) (mul_nonneg hq (le_of_not_gt hi))
  rw [Row.along]
  have h : q j * (-extend (A j).n d) = (A j).r p := div_mul_cancel₀ _ (neg_ne_zero.mpr hjn.ne)
  linarith

theorem at_guard (hp : P.pinned A) {p : R4} (h : P.body A p) {i j : I}
    (hi : (A i).r p = 0) (hj : (A j).r p = 0) {e : L4}
    (he : P.guard A i e) (hj' : (A j).n e < 0) :
    ∃ k, (A k).n e = -1 ∧ (A k).r p = 0 := by
  obtain ⟨k,hk,hk'⟩ := he j hj'
  obtain ⟨x,hx,hx'⟩ := hp k
  have hn (l) (hl : (A l).r p = 0) : 0 ≤ extend (A l).n (embed x-p) := by
    rw [Row.diff_real,hl,sub_zero,Row.at_int];exact_mod_cast hx.2 l
  have := hk' _ (P.diff hx.1 h.1) (hn _ hi) (hn _ hj)
  rw [Row.diff_real,Row.at_int,hx',Int.cast_zero] at this
  exact ⟨k,hk,le_antisymm (by linarith) (h.2 _)⟩
end Pad

end Oda.Concrete.Planar

