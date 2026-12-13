import K90

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Lid
variable (U:S.Lid i j g c)
include U

omit [Fintype I] in
theorem height (hi:S.level i v=0) (hj:S.level j v=0) : S.level g v=1 := by
  change S.sl g v.val=1
  rw [U.plane,show S.sl i v.val=0 from hi,show S.sl j v.val=0 from hj];ring

theorem bump (M:S.Board v i j h k) : ∃ w,S.Board w g j h k ∧ S.level i w=1 := by
  obtain ⟨w,N,hi,_⟩ := M.adjacent (U.height M.i0 M.j0) (by
    rw [U.plane,S.first_main M.i0,S.first_kept M.j0 M.ij.symm];ring)
  exact ⟨w,N,hi⟩

theorem jump (M:S.Board v i j h k) : S.Pos i j h k (1+c) 1 0 0 := by
  obtain ⟨w,N,_⟩ := U.bump M
  obtain ⟨d,hd,hj,hg,hh,hk⟩ := N.switch.unit
  rw [U.plane,hj,mul_one] at hg
  exact ⟨d,hd,by omega,hj,hh,hk⟩

omit [Fintype I] in
theorem cross {e:ℤ} (W:S.Lid j i l e) (hd:∀ r,3≤S.D z r) : 2≤c*e := by
  have a := U.cost hd
  have b := W.cost hd
  have hp := U.positive hd
  have hu := W.positive hd
  by_contra! h
  have ha : c=1 := by nlinarith
  have hb : e=1 := by rw [ha] at h;omega
  rw [ha] at a;rw [hb] at b;omega

theorem high {R:I→Prop} (hj:S.sl j x=2)
    (hi:0≤S.sl i x) (hg:0≤S.sl g x)
    (hi':S.sl i x=0→R i) (hg':S.sl g x=0→R g)
    (ht:∀ r,S.brim i j r→0≤S.sl r x ∧ (S.sl r x=0→R r))
    (hr:S.climb j R) : Site V 1 x := by
  apply high_criterion hj hr
  intro r ha
  rcases U.sides ha with rfl|rfl|hh
  · exact ⟨hi,hi'⟩
  · exact ⟨hg,hg'⟩
  exact ht _ hh

theorem low (hj:S.sl j x=1) (hi:0≤S.sl i x) (hg:0≤S.sl g x)
    (ht:∀ r,S.brim i j r→0≤S.sl r x) : Site V 1 x := by
  apply low_criterion hj
  intro r ha
  rcases U.sides ha with rfl|rfl|hh
  · exact hi
  · exact hg
  exact ht _ hh

end Lid

end Oda.Concrete.Smooth

