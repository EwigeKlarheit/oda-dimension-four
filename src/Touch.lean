import Minors

/-! The support of every actual row meets at least one of any
two independent pairs of walls. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

namespace Walls
variable [Fintype I] (W U : S.Walls z)
theorem downward (v : V) (hv : S.level W.a v = 1) :
    ∃ i : I, W.g v i = -1 := by
  by_contra! h
  have hn (i) : 0 ≤ W.g v i := by have := W.unit v i;have := h i;omega
  let w := embed (S.base W.a) - embed v
  have hw : S.normal W.a w = 1 := by
    unfold w
    rw [map_sub,S.row_on,
      S.row_on,S.at_base]
    unfold level at hv
    exact_mod_cast hv
  rw [S.expansion v w,map_sum] at hw
  have hz : ∑ i, S.normal W.a (-S.normal i w • embed (S.step v i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : S.row i v = S.height i
    · have h₀ : S.normal i w ≤ 0 := by
        unfold w
        rw [map_sub,S.row_on,S.row_on,hi]
        exact sub_nonpos.mpr (by exact_mod_cast S.on_vertex i (S.base W.a))
      rw [map_smul,smul_eq_mul,W.step_eval]
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h₀)
        (neg_nonpos.mpr (by exact_mod_cast hn i))
    simp [step,hi]
  linarith

def touches (c : I) : Prop := ∃ v : V, S.row c v = S.height c ∧
  (S.level W.a v = 0 ∨ S.level W.b v = 0)

theorem hits {c : I} (h : ¬ W.touches c) {v : V} (hv : S.row c v = S.height c) :
    ∃ j : I, (j=W.a ∨ j=W.b) ∧ S.level j v = 1 ∧ S.row j (S.step v c) = 1 := by
  have hf (P : S.Walls z) (hh : ¬ P.touches c) (ht : S.level P.a v = 1) :
      S.row P.a (S.step v c) = 1 := by
    obtain ⟨i,hi⟩ := P.downward v ht
    obtain ⟨w,hw,he⟩ := S.descend v ht i hi
    have hie : c = i := by
      by_contra hne
      have he' : w.val = v.val + (1:ℤ) • S.step v i := by simpa using he
      exact hh ⟨w,S.retained he' c hv hne,Or.inl hw⟩
    rw [hie]
    unfold g speed at hi
    omega
  by_cases h₁ : S.level W.a v = 1
  · exact ⟨W.a,Or.inl rfl,h₁,hf W h h₁⟩
  have hb : S.level W.b v = 1 := by
    have hn : S.level W.a v ≠ 0 := fun he => h ⟨v,hv,Or.inl he⟩
    have hn' : S.level W.b v ≠ 0 := fun he => h ⟨v,hv,Or.inr he⟩
    have := W.box v;have := W.depth v
    omega
  have hn : ¬W.swap.touches c := by
    rintro ⟨u,hu,hor⟩; exact h ⟨u,hu,hor.symm⟩
  exact ⟨W.b,Or.inr rfl,hb,hf W.swap hn hb⟩

theorem meet (hsep : ∀ i, i=W.a ∨ i=W.b → i ≠ U.a ∧ i ≠ U.b) (c : I) :
    W.touches c ∨ U.touches c := by
  by_contra! h
  obtain ⟨v,hv⟩ := S.touches c
  obtain ⟨i,hi,hi',hi''⟩ := W.hits h.1 hv
  obtain ⟨j,hj,hj',hj''⟩ := U.hits h.2 hv
  have hne : j ≠ i := by
    intro he;subst j
    exact hj.elim (hsep i hi).1 (hsep i hi).2
  obtain ⟨w,hw,he⟩ := S.descend v hi' c (by unfold speed; rw [hi''])
  have h₁ : S.row i w = S.height i := (S.level_zero _ _).mp hw
  have h₂ : S.row j w = S.height j := by rw [he,map_add,hj''];unfold level at hj';omega
  have h₃ : S.row i v ≠ S.height i := by unfold level at hi';omega
  have hd := S.reverse_direction (show w.val=v.val+(1:ℤ) • S.step v c by simpa using he) hv h₁ h₃
  have h₄ := S.off_step w j i h₂ hne
  have h₅ := S.at_step w i h₁
  rw [hd,map_smul,smul_eq_mul,normal,extend_at,hj''] at h₄
  rw [hd,map_smul,smul_eq_mul,normal,extend_at,hi''] at h₅
  linarith

end Walls
end Oda.Concrete.Smooth
