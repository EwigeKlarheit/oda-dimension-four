import K12

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T : S.Triangle v y₁ y₂ i j g h k 1 c d')
include T

theorem paired_one (hc : 2≤c) : S.Cmp i j h k 1 0 :=
  fun _ _ ht hs he => T.one_cost (by omega) (by omega) (by omega)

omit [Fintype I] in
theorem lower (hp : S.Pos i j h k t s m n) (he : t+s=3) : 2 ≤ c*m+d'*n := by
  have := T.bound hp;omega

omit [Fintype I] in
theorem summed (hh : S.Near z i j) : 7 ≤ c*S.D z h+d'*S.D z k := by
  have := T.depth z;have := hh.high g;have := hh.wi;have := hh.wj;omega

theorem axial_cover (hp : S.Pos i j h k t s m 0) (he : t+s=3) : S.Covers i j h k m 0 := by
  have hn := hp.nn
  have h₂ := T.lower hp he
  rw [mul_zero,add_zero] at h₂
  have h₀ := pos_of_mul_pos_left (show 0<c*m by omega) hn.2.2.1
  have h₁ := pos_of_mul_pos_right (show 0<c*m by omega) h₀.le
  by_cases hc : 2≤c
  · exact ⟨1,0,T.paired_one hc,h₁,le_rfl⟩
  have hcc : c=1 := by omega
  subst hcc
  rw [one_mul] at h₂
  by_cases hr : S.climb h (fun r => r=g ∨ r=k)
  · exact ⟨2,0,fun _ _ ht hs e => T.axis_two hr ht hs e,h₂,le_rfl⟩
  obtain ⟨l,a,b,U⟩ := T.stop hr
  have hu := T.cap_bound U hp he
  simp only [mul_zero,add_zero] at hu
  have hm : 3≤m := by
    by_contra! h'
    rw [show m=2 by omega] at hu;norm_num at hu
  have ha : 2≤a := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (show a≤1 by omega) (show 0≤m-2 by omega)
    omega
  exact ⟨3,0,fun _ _ ht hs e => T.three U ha (by omega) (by omega) e,hm,le_rfl⟩

end Triangle

end Oda.Concrete.Smooth

