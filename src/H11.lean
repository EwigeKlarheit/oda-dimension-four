import H10

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (A : I → Row)
theorem full [Fintype I] [Nonempty I] (hb : P.bounded A)
    (hpin : P.pinned A) (hf : P.fan A) : P.Integral A := by
  refine ⟨?_,fun p h => P.bottom A hb hpin hf h⟩
  intro p hp X
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨_,e,_,_,he,_,he',_⟩ := hf i
  have move (d : R4) (hd : d ∈ P.axis) (hne : d ≠ 0) (hs : 0 ≤ extend X.n d) :
      ∃ m, P.holds A m ∧ X.r p ≤ (X.s m:ℝ) := by
    obtain ⟨t,j,ht,hq,_,hj⟩ := P.hit A hb hd hne hp
    obtain ⟨m,hm,_,hm'⟩ := P.bottom A hb hpin hf hq j hj X
    rw [Row.along] at hm'
    exact ⟨m,hm,(le_add_of_nonneg_right (mul_nonneg ht hs)).trans hm'⟩
  rcases le_total 0 (extend X.n (embed e)) with h|h
  · exact move _ he (e_ne he') h
  exact move _ (P.axis.neg_mem he) (neg_ne_zero.mpr (e_ne he'))
    (by rw [map_neg];exact neg_nonneg.mpr h)

def pinCost (i : I) (t : ℤ) := ∃ m, P.holds A m ∧ (A i).s m = t

theorem round_offsets (hs : ∃ m, P.holds A m) :
    ∃ c : I → ℤ, (∀ i, 0 ≤ c i) ∧ (∀ x, P.holds A x → ∀ i, c i ≤ (A i).s x) ∧
      ∀ i, ∃ m, P.holds A m ∧ (A i).s m = c i := by
  obtain ⟨m,hm⟩ := hs
  have h (i : I) : ∃ t : ℤ, P.pinCost A i t ∧ ∀ x, P.holds A x → t ≤ (A i).s x := by
    obtain ⟨_,⟨x,hx,rfl⟩,ht⟩ := Int.exists_greatest_of_bdd
      (P:=fun u => ∃ x, P.holds A x ∧ -(A i).s x = u)
      ⟨0,by rintro _ ⟨y,hy,rfl⟩;exact neg_nonpos.mpr (hy.2 i)⟩ ⟨_,m,hm,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,fun y hy => neg_le_neg_iff.mp (ht _ ⟨y,hy,rfl⟩)⟩
  choose c hc he using h
  refine ⟨c,?_,fun x hx i => he i x hx,hc⟩
  intro i
  obtain ⟨x,hx,e⟩ := hc i
  rw [← e];exact hx.2 _

def crop (c : I → ℤ) (i : I) : Row := ⟨(A i).n,(A i).c - c i⟩
theorem crop_real (c : I → ℤ) (i) (p) :
    (crop A c i).r p = (A i).r p - c i := by simp [Row.r,crop];ring

theorem crop_int (c : I → ℤ) (i) (p) :
    (crop A c i).s p = (A i).s p - c i := by simp [Row.s,crop];ring

end Pad

end Oda.Concrete.Planar

