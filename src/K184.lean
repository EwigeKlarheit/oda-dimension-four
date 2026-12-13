import K183

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r 1 0 c d')
include B
theorem paired_end (F:S.Final i j) (P:∀u:V, S.level h u=0 → S.level l u=0 →
    ∀f:I, S.brim l h f → S.level f u≠0 → 0<S.sl f (S.warp h u)) : False := by
  classical
  have hil:i≠l := by rintro rfl;have := B.first;have := B.top.i0;omega
  let U:Finset I:={i,l}
  have L:S.Collar h U := by
    constructor
    · simp [U,B.base.ih.symm,B.top.ih.symm]
    intro x
    simp [U,hil,B.side];ring
  apply F h B.base.ih B.base.jh U L (.inl (by simp [U]))
  intro u hu f hf ht hd
  obtain ⟨w,hw,hw',he⟩:=L.change_label hu (j:=i) (by simp [U])
  have hw₀:S.level l w=0 := by
    have := B.side w.val
    rw [show S.sl i w.val=1 from hw',show S.sl h w.val=0 from hw,zero_mul] at this
    change S.sl l w.val=0;omega
  have hf₀:S.level f w≠0 := by
    intro hh
    exact hd (extra_iff.mp (he ▸ (extra_iff.mpr ⟨hh,hf.2,ht⟩ : f∈extra S h U w) :
      f∈extra S h U u)).1
  have hv:S.warp h w=S.warp h u := by
    apply S.sl_ext u
    intro e hE
    by_cases h' : e=h
    · subst e;rw [warp_zero hw,warp_zero hu]
    by_cases e' : e∈U
    · rw [L.warp_all hu e',L.warp_all hw e']
    have hm:=extra_iff.mp (he.symm ▸ (extra_iff.mpr ⟨hE,h',e'⟩):e∈extra S h U w)
    rw [warp_hold hm.1 h',warp_hold hE h']
  rw [← hv]
  rcases B.inner_lid.sides hf with rfl|rfl|hr
  · simp [U] at ht
  · simp [U] at ht
  exact P w hw hw₀ f hr hf₀
end Bend

end Oda.Concrete.Smooth

