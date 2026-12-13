import K1

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem support (t s a b : ℤ) : S.Pos i j h k t s a b ↔ ∀ g,
    0 ≤ S.level g v + S.speed v (S.row g) i*t + S.speed v (S.row g) j*s +
        S.speed v (S.row g) h*a + S.speed v (S.row g) k*b := by
  constructor
  · rintro ⟨x,hx,ht,hs,ha,hb⟩ g
    have := (S.sl_iff _).mp hx g
    rwa [M.row_sl g x,ht,hs,ha,hb] at this
  intro hh
  obtain ⟨x,ht,hs,ha,hb⟩ := M.site t s a b
  refine ⟨x,(S.sl_iff _).mpr ?_,ht,hs,ha,hb⟩
  intro g;rw [M.row_sl g x,ht,hs,ha,hb];exact hh g

theorem mix {t₁ s₁ a₁ b₁ t₂ s₂ a₂ b₂ n m : ℤ}
    (h₁ : S.Pos i j h k t₁ s₁ a₁ b₁) (h₂ : S.Pos i j h k t₂ s₂ a₂ b₂)
    (hn : 0<n) (hm : 0≤m) (hm' : m≤n)
    (ht : n*t=(n-m)*t₁ + m*t₂) (hs : n*s=(n-m)*s₁ + m*s₂)
    (ha : n*a=(n-m)*a₁ + m*a₂) (hb : n*b=(n-m)*b₁ + m*b₂) :
    S.Pos i j h k t s a b := by
  apply (M.support _ _ _ _).mpr
  intro g
  have h₃ := mul_nonneg (sub_nonneg.mpr hm') ((M.support _ _ _ _).mp h₁ g)
  have h₄ := mul_nonneg hm ((M.support _ _ _ _).mp h₂ g)
  apply nonneg_of_mul_nonneg_right _ hn
  linear_combination h₃ + h₄ - S.speed v (S.row g) i * ht - S.speed v (S.row g) j * hs -
    S.speed v (S.row g) h * ha - S.speed v (S.row g) k * hb

theorem along_j {s₁ s₂ : ℤ} (h₁ : S.Pos i j h k t s₁ a b)
    (h₂ : S.Pos i j h k t s₂ a b) (ha : s₁ ≤ s) (hb : s ≤ s₂) : S.Pos i j h k t s a b := by
  rcases ha.eq_or_lt with he|he
  · rwa [← he]
  apply M.mix (n:=s₂-s₁) (m:=s-s₁) h₁ h₂ (by omega) (by omega) (by omega) <;> ring

end Board

end Oda.Concrete.Smooth

