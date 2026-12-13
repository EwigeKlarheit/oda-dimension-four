import K15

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
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 1)
include T

theorem exception (hz : S.Near z i j) (hu : ¬ S.Cmp i j h k 1 1)
    (he : ¬ S.climb h (fun r => r=g ∨ r=k)) : S.PairedList i j h k ∧ S.Margin z i j h k := by
  obtain ⟨U,hn,hl⟩ := T.exception_three hz hu he
  have W := (T.swap.exception_three hz (fun h => hu h.swap) hn).1.swap
  constructor
  · intro t s m n e hp
    have ht := hl e hp
    have h' := hp.nn
    let u := min m 3
    have hu' : 0≤u ∧ u≤3 ∧ u≤m ∧ 3-u≤n := by unfold u;omega
    refine ⟨u,3-u,?_,hu'.2.2.1,hu'.2.2.2⟩
    intro t s ht hs heq
    apply T.base.mix (n:=3) (m:=u) (W ht hs heq) (U ht hs heq) (by omega)
      hu'.1 hu'.2.1 <;> ring
  intro A B hA hB
  have h₁ : (3:ℝ)≤S.D z h := by exact_mod_cast hz.high h
  have h₂ : (3:ℝ)≤S.D z k := by exact_mod_cast hz.high k
  have h₃ : (7:ℝ)≤(S.D z h:ℝ)+S.D z k := by
    exact_mod_cast (show 7≤S.D z h+S.D z k by have := T.summed hz;omega)
  rcases le_total A B with hf|hf
  · refine ⟨3,0,U,?_⟩;push_cast
    linarith [mul_le_mul_of_nonneg_left h₃ hA,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hf)]
  refine ⟨0,3,W,?_⟩;push_cast
  linarith [mul_le_mul_of_nonneg_left h₃ hB,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hf)]

theorem ones (hz : S.Near z i j) : S.PairedList i j h k ∧ S.Margin z i j h k := by
  by_cases hu : S.Cmp i j h k 1 1
  · exact T.same_mixed hz hu
  by_cases he : S.climb h (fun r => r=g ∨ r=k)
  · by_cases hf : S.climb k (fun r => r=g ∨ r=h)
    · exact T.two_tops hz he hf
    obtain ⟨U,W⟩ := T.swap.exception hz (fun t => hu t.swap) hf
    exact ⟨U.swap,W.swap⟩
  exact T.exception hz hu he

end Triangle

end Oda.Concrete.Smooth

