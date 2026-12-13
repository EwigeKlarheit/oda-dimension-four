import Ties

/-! The even-lattice interval for the correction along the primitive fibre. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Diagonal
variable {I : Type*}

namespace Press
variable (P : Press I)

variable [Fintype I] {i j : I}

theorem overlap (hi : P.b i=1 ∨ P.b i= -1) (hj : P.b j=1 ∨ P.b j= -1) :
    -P.d j-P.b j*P.a j ≤ P.d i-P.b i*P.a i := by
  have h : -(P.d j:ℝ)-P.b j*P.a j ≤ (P.d i:ℝ)-P.b i*P.a i := by
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj] <;> push_cast
    · have := P.same (.inl rfl) hj hi
      unfold h at this;linarith
    · have := P.wide_all (t:=1) (by norm_num) i j hi hj
      unfold h at this;linarith
    · have := P.wide_all (t:= -1) (by norm_num) j i hj hi
      unfold h at this;linarith
    · have := P.same (.inr rfl) hi hj
      unfold h at this;linarith
  exact_mod_cast h

theorem shift : ∃ l : ℤ, ∀ j, -P.d j ≤ P.a j + 2*l*P.b j ∧ P.a j + 2*l*P.b j ≤ P.d j := by
  classical
  let G := (Finset.univ : Finset I).filter (fun i => P.b i=1 ∨ P.b i= -1)
  have hg (i : I) : i ∈ G ↔ P.b i=1 ∨ P.b i= -1 := by simp [G]
  obtain ⟨v,hv⟩ := P.pos
  obtain ⟨i,hi,hu⟩ := Finset.exists_min_image G (fun k => P.d k-P.b k*P.a k)
    ⟨v,(hg v).mpr (.inl hv)⟩
  have hi' := (hg i).mp hi
  obtain ⟨n,hn⟩ := P.parity i
  obtain ⟨l,hl⟩ : ∃ l : ℤ, 2*l = P.d i-P.b i*P.a i := by
    rcases hi' with h|h <;> rw [h]
    · exact ⟨n,by omega⟩
    · exact ⟨n+P.a i,by omega⟩
  refine ⟨l,?_⟩
  intro j
  by_cases h : P.b j=0
  · have := P.flat j h
    have := P.depth j
    rw [h,mul_zero];omega
  have hj : P.b j=1 ∨ P.b j= -1 := by have := P.unit j;omega
  have h₁ := (P.overlap hi' hj).trans hl.ge
  have h₂ := hl.le.trans (hu j ((hg j).mpr hj))
  rcases hj with hj|hj <;> rw [hj] at h₁ h₂ ⊢ <;> omega

end Press
end Oda.Diagonal
