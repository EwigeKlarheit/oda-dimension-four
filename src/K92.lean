import K91

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- Three labels need not have height coefficient one.  Over a fixed label, all
remaining directions come from the corresponding common base. -/
structure Spring (S:Smooth V I) (i j g h:I) (c:ℤ) : Prop where
  gh : g≠h
  gi : g≠i
  gj : g≠j
  plane (x:L4) : S.sl g x=1-S.sl i x-S.sl j x+c*S.sl h x

omit [Fintype I] in
theorem Triangle.spring (T:S.Triangle v y₁ y₂ i j g h k 1 c 0) : S.Spring i j g h c :=
  ⟨T.east.ih,T.north.ij.symm,T.east.ij,fun x=>by rw [T.plane];ring⟩

namespace Spring
variable (W:S.Spring i j g h c)
include W

omit [Fintype I] in
theorem switch : S.Spring j i g h c :=
  ⟨W.gh,W.gj,W.gi,fun x=>by rw [W.plane];ring⟩

omit [Fintype I] in
theorem cost (hd:∀ r,3≤S.D z r) : S.D z i+S.D z j+1≤c*S.D z h := by
  have a := W.plane (z-0)
  simp only [sl_sub] at a;linarith only [a,W.plane 0,hd g]

theorem drop (hi:S.level i v=0) (hg:S.level g v=0) (hh:S.level h v=0)
    (hl:S.level l v=0) (hn:l≠g) : ∃w:V,S.level i w=0 ∧ S.level j w=0 ∧ S.level l w=0 := by
  obtain ⟨w,n,hn',hw⟩ := S.edge_exists v g ((S.level_zero _ _).mp hg)
  have keep (r:I) (he:S.level r v=0) (hne:g≠r) :=
    S.base_edge he ((S.level_zero _ _).mp hg) hne hw
  have hi' := keep _ hi W.gi
  have hh' := keep _ hh W.gh
  have hg' : S.sl g w.val=n := by
    rw [hw,S.sl_shift,show S.sl g v.val=0 from hg,S.coeff_unit hg];ring
  have he := W.plane w.val
  rw [show S.sl i w.val=0 from hi',show S.sl h w.val=0 from hh',mul_zero] at he
  have : 0≤S.sl j w.val := S.level_nonneg _ _
  exact ⟨w,hi',show S.sl j w.val=0 by omega,keep _ hl hn.symm⟩

theorem sides (ha:S.adjacent h l) : l=i ∨ l=j ∨ l=g ∨ S.brim i j l := by
  obtain ⟨⟨v,hh,hl⟩,_⟩ := ha
  by_cases hi : l=i
  · exact .inl hi
  by_cases hj : l=j
  · exact .inr (.inl hj)
  by_cases hg : l=g
  · exact .inr (.inr (.inl hg))
  refine .inr (.inr (.inr ⟨hi,hj,?_⟩))
  have hc := W.plane v.val
  rw [show S.sl h v.val=0 from hh,mul_zero] at hc
  change S.level g v=1-S.level i v-S.level j v+0 at hc
  have := S.level_nonneg g v;have := S.level_nonneg i v;have := S.level_nonneg j v
  by_cases h₁:S.level i v=0
  · by_cases h₂:S.level j v=0
    · exact ⟨v,h₁,h₂,hl⟩
    exact W.drop h₁ (by omega) hh hl hg
  obtain ⟨w,hw,hw',hw''⟩ := W.switch.drop (v:=v) (by omega) (by omega) hh hl hg
  exact ⟨w,hw',hw,hw''⟩

end Spring

end Oda.Concrete.Smooth

