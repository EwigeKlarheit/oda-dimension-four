import K14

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

theorem exception_three (hz : S.Near z i j) (hu : ¬ S.Cmp i j h k 1 1)
    (he : ¬ S.climb h (fun r => r=g ∨ r=k)) :
    S.Cmp i j h k 3 0 ∧ ¬ S.climb k (fun r => r=g ∨ r=h) ∧
    ∀ ⦃t s m n : ℤ⦄, t+s=3 → S.Pos i j h k t s m n → 3≤m+n := by
  obtain ⟨l,a,b,U⟩ := T.stop he
  have hb : b= -1 := by
    have := U.gain
    by_contra! h'
    exact hu (fun _ _ ht hs hs' => T.offaxis U (by omega) (by omega)
      (by omega) (by omega) (by omega))
  subst hb
  have ha : 2≤a := by
    have hv := U.depth z
    have : S.D z g=S.D z h+S.D z k-4 := by
      rw [T.depth,hz.wi,hz.wj];ring
    by_contra! hn
    have hg := hz.high g;have := hz.high l
    linarith [mul_le_mul_of_nonneg_right (show a≤1 by omega) (show 0≤S.D z g by omega)]
  refine ⟨fun _ _ ht hs e => T.three U ha (by omega) (by omega) e,?_,?_⟩
  · rintro ⟨x,hx,hx₁,hx₂⟩
    have := (S.sl_iff _).mp hx l
    rw [U.wall,hx₂ _ (.inl rfl),hx₂ _ (.inr rfl),mul_zero] at this;omega
  intro t s m n e hp
  have hv := T.lower hp e
  by_contra! hn
  have := T.cap_bound U hp e
  rw [show m+1*n-2=0 by omega,mul_zero] at this;omega

end Triangle

end Oda.Concrete.Smooth

