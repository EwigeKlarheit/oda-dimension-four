import K29

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem vertical_on
    (hw : ∀ x, S.sl j x=0 → S.sl i x=1-S.sl g x+a*S.sl h x+b*S.sl k x)
    (ha : 0≤a) : S.Pos g j h k 1 0 1 0 := by
  have hv : S.level g v = 1 := by
    have hc := hw v.val M.j0
    rw [show S.sl i v.val=0 from M.i0,show S.sl h v.val=0 from M.h0,
      show S.sl k v.val=0 from M.k0,mul_zero,mul_zero] at hc
    change S.sl g v.val=1;omega
  have hs : S.sl g (S.firstSite v i)=0 := by
    have hc := hw (S.firstSite v i) (S.first_kept M.j0 M.ij.symm)
    rw [S.first_main M.i0,S.first_kept M.h0 M.ih.symm,
      S.first_kept M.k0 M.ik.symm,mul_zero,mul_zero] at hc;omega
  have ht : 1≤S.sl g (S.firstSite v h) := by
    have hc := hw (S.firstSite v h) (S.first_kept M.j0 M.jh)
    rw [S.first_kept M.i0 M.ih,S.first_main M.h0,
      S.first_kept M.k0 M.hk.symm,mul_one,mul_zero] at hc;omega
  obtain ⟨x,hx,hg,hh,hj,hk⟩ := M.rotate.swap.vertical hv hs ht
  exact ⟨x,hx,hg,hj,hh,hk⟩

theorem blend {t₁ t₂ t₃ a₁ a₂ a₃ e f u L : ℤ}
    (h₁ : S.Pos i j h k t₁ s a₁ b) (h₂ : S.Pos i j h k t₂ s a₂ b)
    (h₃ : S.Pos i j h k t₃ s a₃ b)
    (hl : 0<L) (he : 0≤e) (hf : 0≤f) (hu : 0≤u) (hw : e+f+u=L)
    (ht : L*t=e*t₁ + f*t₂ + u*t₃) (ha : L*a=e*a₁ + f*a₂ + u*a₃) :
    S.Pos i j h k t s a b := by
  apply (M.support _ _ _ _).mpr
  intro g
  have h₄ := mul_nonneg he ((M.support _ _ _ _).mp h₁ g)
  have h₅ := mul_nonneg hf ((M.support _ _ _ _).mp h₂ g)
  have h₆ := mul_nonneg hu ((M.support _ _ _ _).mp h₃ g)
  apply nonneg_of_mul_nonneg_right _ hl
  linear_combination h₄ + h₅ + h₆ - S.speed v (S.row g) i * ht -
    S.speed v (S.row g) h * ha +
    (S.level g v + S.speed v (S.row g) j*s + S.speed v (S.row g) k*b) * hw

end Board

end Oda.Concrete.Smooth

