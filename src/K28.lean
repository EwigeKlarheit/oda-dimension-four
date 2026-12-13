import K27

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
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem mixed_x (hp : S.Pos i g h k 1 0 m n) (hq : S.Pos i j h k 1 0 m n)
    (hc : 1≤c*m+d'*n) : S.Pos i j h k 1 2 m n := by
  obtain ⟨x,hx,hi,hg,hh,hk⟩ := hp
  rw [B.high,hi,hh,hk,sub_self,mul_zero] at hg
  exact B.base.along_j hq ⟨_,hx,hi,rfl,hh,hk⟩ (by omega) (by omega)

theorem unit_x (ha : 0≤a) (hc : 1≤c) : S.Pos i j h k 1 2 1 0 := by
  obtain ⟨u,N,_⟩ := B.bottom
  exact B.mixed_x (B.top.vertical_unit B.side ha) (N.vertical_unit B.side ha)
    (by rw [mul_one,mul_zero];omega)

theorem strip_x (ha : a= -1) (hm : 0≤m) (hb : m≤b)
    (hc : 1≤c*m+d') : S.Pos i j h k 1 2 m 1 := by
  subst ha
  obtain ⟨u,N,_⟩ := B.bottom
  exact B.mixed_x (B.top.vertical_strip B.side hm hb) (N.vertical_strip B.side hm hb)
    (by rw [mul_one];omega)

omit [Fintype I] in
theorem positive (hz : S.Near z i j) : (1≤a ∨ 1≤b) ∧ (1≤c ∨ 1≤d') := by
  have h₁ := hz.high h;have h₂ := hz.high k;have h₃ := B.rate
  have h₄ (x y : ℤ) (he : 1≤x*S.D z h+y*S.D z k) : 1≤x ∨ 1≤y := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (show x≤0 by omega) (show 0≤S.D z h by omega)
    have := mul_nonpos_of_nonpos_of_nonneg (show y≤0 by omega) (show 0≤S.D z k by omega)
    omega
  have := B.depth hz
  exact ⟨h₄ _ _ (by omega),h₄ _ _ (by omega)⟩

end Bend

end Oda.Concrete.Smooth

