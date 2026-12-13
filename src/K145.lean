import K144

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem step_positive (S:Smooth V I) (hi:S.level i v=0) (hl:2≤S.level l v) :
    0<S.sl l (S.firstSite v i) := by
  have hp := (S.sl_iff _).mp (S.unit_site v i) l
  by_contra! hs
  have he := hs.antisymm hp
  rw [firstSite,S.sl_add] at he
  obtain ⟨u,n,hn,hu⟩ := S.edge_exists v i ((S.level_zero _ _).mp hi)
  have ht : 0 ≤ S.sl l u.val := S.level_nonneg _ _
  rw [hu,S.sl_shift] at ht
  change 2≤S.sl l v.val at hl
  have h₁ : n=1 := by
    by_contra! h
    nlinarith [mul_pos (show 0<n-1 by omega) (show 0<S.row l (S.step v i) by omega)]
  rw [h₁,one_mul] at ht
  have he' : S.level l u=0 := by change S.sl l u.val=0;rw [hu,S.sl_shift,h₁,one_mul];omega
  have hne : S.row l v≠S.height l := by
    intro h
    have : S.sl l v.val=0 := (S.level_zero _ _).mpr h
    omega
  have := S.reverse_unit hu ((S.level_zero _ _).mp hi) ((S.level_zero _ _).mp he') hne
  omega

structure Jam (S:Smooth V I) (z:L4) (i j h k:I) (H b c d':ℤ) : Prop where
  weak : c= -1 ∨ c=0
  steep : 1≤d'
  focus : S.Pos i j h k 1 2 0 1
  two : ¬S.Pos i j h k 1 2 0 2
  one : 1≤c+d' → ¬ S.Pos i j h k 1 2 1 1
  one2 : c= -1 → d'=1 → ¬ S.Pos i j h k 1 2 1 2
  pp : ∃u q, S.Pos i j h k 1 2 u q ∧ 1≤u
  qq : (c=0 ∨ d'=1) → ∃u q, S.Pos i j h k 1 2 u q ∧ 1≤q-1+c*u
  either : (2≤H+b ∧ (∃u q,S.Pos i j h k 1 2 u q ∧ S.D z h<u) ∧
    ∀ q, ¬(S.Pos i j h k 1 2 1 q ∧ S.Pos i j h k 1 2 1 (q+1))) ∨
    (c=0 ∧ ∃u q,S.Pos i j h k 1 2 u q ∧ S.D z k<q)

end Oda.Concrete.Smooth

