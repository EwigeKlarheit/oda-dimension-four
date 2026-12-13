import K196

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem layer_two (S:Smooth V I) : S.layer 2 := by
  rintro z hz hd ⟨j,hj⟩
  by_cases hw:S.wide z
  · by_cases ht:S.tied z
    · exact S.d2_tied z hz hd ht hw
    have hu:S.Unique z j := by
      refine ⟨⟨hd,hj⟩,?_⟩
      intro i hi
      have hne:S.D z i≠2 := fun he=>ht ⟨i,j,he,hj,hi⟩
      have := hd i;omega
    exact hu.split hz
  unfold wide at hw
  push Not at hw
  obtain ⟨u,hu,hb⟩:=hw
  exact S.split_small z hz hd u hu (fun v=>by have := hb v;omega)

theorem split_unless_one (hz:Site V 2 z) (hn:∀i,S.D z i≠1) : Split V z := by
  have hd:=S.nonnegative z hz
  by_cases h₀:∃i,S.D z i=0
  · obtain ⟨i,hi⟩:=h₀
    exact S.boundary z hz (fun j=>by have := hd j;have := hn j;omega) i hi
  push Not at h₀
  have h₂:∀i,2≤S.D z i := fun j=>by have := hd j;have := hn j;have := h₀ j;omega
  by_cases e₂:∃i,S.D z i=2
  · exact S.layer_two z hz h₂ e₂
  push Not at e₂
  have h₃:∀i,3≤S.D z i := fun j=>by have := h₂ j;have := e₂ j;omega
  by_cases e₃:∃i,S.D z i=3
  · exact third_split h₃ e₃
  push Not at e₃
  exact S.deep z (fun j=>by have := h₃ j;have := e₃ j;omega)

end Oda.Concrete.Smooth

