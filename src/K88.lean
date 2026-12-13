import K87

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- On j=0 the i-height has a true opposite facet at height one. -/
structure Lid (S : Smooth V I) (i j g:I) (e:ℤ) : Prop where
  diff : g≠j
  plane (d:L4) : S.sl g d=1-S.sl i d+e*S.sl j d

namespace Lid
variable (U:S.Lid i j g c)
include U

omit [Fintype I] in
theorem cost (hd:∀ r, 3≤S.D z r) : S.D z i+1≤c*S.D z j := by
  have h := U.plane (z-0)
  simp only [sl_sub] at h
  linarith only [h,U.plane 0,hd g]

omit [Fintype I] in
theorem positive (hd:∀ r, 3≤S.D z r) : 0<c :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by have := hd i;omega) (U.cost hd))
    (by have := hd j;omega)

theorem sides (ha:S.adjacent j h) : h=i ∨ h=g ∨ S.brim i j h := by
  obtain ⟨⟨v,hv,hh⟩,hn⟩ := ha
  by_cases he : h=i
  · exact .inl he
  by_cases hg : h=g
  · exact .inr (.inl hg)
  refine .inr (.inr ⟨he,hn,?_⟩)
  by_cases ha : S.level i v=0
  · exact ⟨v,ha,hv,hh⟩
  have hu : S.level g v=0 := by
    have ht := U.plane v.val
    rw [show S.sl j v.val=0 from hv,mul_zero] at ht
    change S.level g v=1-S.level i v+0 at ht
    have := S.level_nonneg g v;have := S.level_nonneg i v;omega
  have hne := U.diff
  obtain ⟨w,n,hn',hw⟩ := S.edge_exists v g ((S.level_zero _ _).mp hu)
  have hj := S.base_edge hv ((S.level_zero _ _).mp hu) hne hw
  have ht := U.plane w.val
  rw [show S.sl j w.val=0 from hj,mul_zero] at ht
  have hg' : S.sl g w.val=n := by
    rw [hw,S.sl_shift,show S.sl g v.val=0 from hu,S.coeff_unit hu];ring
  have hp : 0≤S.sl i w.val := S.level_nonneg i w
  exact ⟨w,show S.sl i w.val=0 by omega,hj,S.base_edge hh ((S.level_zero _ _).mp hu) (Ne.symm hg) hw⟩

end Lid

end Oda.Concrete.Smooth

