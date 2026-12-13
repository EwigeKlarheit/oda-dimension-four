import K16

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
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 d')
include T

theorem nonpos_cap (hz : S.Near z i j) (hd : d'≤0) (U : S.TriCap i j g h k l a b)
    (hb : b<1-d') : S.Cmp i j h k 3 0 ∧ ∀ ⦃t s m n : ℤ⦄, t+s=3 →
      S.Pos i j h k t s m n → 3≤m := by
  have ha : 2≤a := by
    have h₁ := U.depth z
    have h₂ := T.depth z
    rw [hz.wi,hz.wj] at h₂
    by_contra! hn
    have hg := hz.high g;have := hz.high l;have := hz.high k
    linarith [mul_le_mul_of_nonneg_right (show a≤1 by omega) (show 0≤S.D z g by omega),
      mul_nonpos_of_nonpos_of_nonneg (show b+d'≤0 by omega) (show 0 ≤ S.D z k by omega)]
  refine ⟨fun _ _ ht hs e => T.three U ha (by omega) (by omega) e,?_⟩
  intro t s m n he hp
  have h₁ := T.lower hp he
  have h₂ := T.cap_bound U hp he
  have h₃ := mul_nonpos_of_nonpos_of_nonneg hd hp.nn.2.2.2
  by_contra! hn
  have h₄ : b*n ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg (show b+d'≤0 by omega) hp.nn.2.2.2
    rw [add_mul] at this;omega
  rw [show m+d'*n-2=0 by omega,mul_zero] at h₂;omega

theorem nonpos (hz : S.Near z i j) (hd : d'≤0) : S.PairedList i j h k ∧ S.Margin z i j h k := by
  have h₀ := T.summed hz
  have h₁ := hz.high k
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hd (show 0≤S.D z k by omega)
  have hm : ∀ t s m n, t+s=3 → S.Pos i j h k t s m n → 2≤m := by
    intro t s m n he hp
    have := T.lower hp he
    have := mul_nonpos_of_nonpos_of_nonneg hd hp.nn.2.2.2;omega
  by_cases hr : S.climb h (fun r => r=g ∨ r=k)
  · have hc : S.Cmp i j h k 2 0 := fun _ _ ht hs e => T.axis_two hr ht hs e
    exact ⟨fun _ _ _ _ he hp => ⟨2,0,hc,hm _ _ _ _ he hp,hp.nn.2.2.2⟩,
      hc.margin (by omega) (by omega)⟩
  obtain ⟨l,a,b,U⟩ := T.stop hr
  by_cases hb : b<1-d'
  · obtain ⟨hc,hl⟩ := T.nonpos_cap hz hd U hb
    exact ⟨fun _ _ _ _ he hp => ⟨3,0,hc,hl he hp,hp.nn.2.2.2⟩,
      hc.margin (by omega) (by omega)⟩
  have hg := T.swap.gain
  have hc : S.Cmp i j h k (2-d') 1 := fun _ _ ht hs e =>
    T.offaxis U (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_,hc.margin (by omega) (by omega)⟩
  intro t s m n he hp
  by_cases h : n=0
  · subst n;exact T.axial_cover hp he
  have hu : 1≤n := by have := hp.nn;omega
  have := T.lower hp he
  exact ⟨2-d',1,hc,by have := mul_le_mul_of_nonpos_left hu hd;omega,hu⟩

end Triangle

end Oda.Concrete.Smooth

