import L76

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Blank
variable (X:S.Blank v i j h k)
include X

omit [Fintype I] in
theorem swap : S.Blank v i j k h:=⟨X.frame.swap,X.y.swap,X.x.swap,fun h=>X.gap h.swap⟩

theorem axes (Q:S.Pos i j h k 1 0 a b) : a=0 ∨ b=0:=by
  obtain ⟨_,_,ha,hb⟩:=Q.nn
  by_contra! hh
  apply X.gap
  apply (X.frame.support _ _ _ _).mpr
  intro l
  have h₁:=(X.frame.support _ _ _ _).mp Q l
  have h₂:=mul_nonneg (show 0≤b-1 by omega) ((X.frame.support _ _ _ _).mp X.x l)
  have h₃:=mul_nonneg (show 0≤a-1 by omega) ((X.frame.support _ _ _ _).mp X.y l)
  apply nonneg_of_mul_nonneg_right _ (show 0<a+b-1 by omega)
  linear_combination h₁+h₂+h₃

theorem short : ¬ S.Pos i j h k 1 0 2 0 ∨ ¬ S.Pos i j k h 1 0 2 0:=by
  by_contra! hh
  exact X.gap (X.frame.mix (n:=2) (m:=1) hh.1 hh.2.swap (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))

theorem narrow (hn:¬ S.Pos i j h k 1 0 2 0) (U:S.Shelter v w i j h k l n a b e) :
    n+a=1:=by
  have h₁:=U.lower X.x
  have h₂:=U.upper U.top.unit
  by_contra h
  exact hn (X.frame.along_h X.frame.unit h₂ (by decide) (by simp only [mul_one,mul_zero,add_zero] at h₁ ⊢;omega))

end Blank

end Oda.Concrete.Smooth

