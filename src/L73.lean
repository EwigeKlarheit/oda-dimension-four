import L72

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

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i k g h j 1 c d')
include T

theorem off_stamp {p:R4} (H:S.InnerRim i j p)
    (he:¬S.pack p k-S.floors p k≤c*(S.pack p h-S.floors p h)):
    ¬S.ExactFace i j p h:=by
  rintro ⟨x,X,xh⟩
  apply he
  have eq:=T.plane x
  rw [X.1,X.2.1,xh,mul_one] at eq
  have hh:=T.packed p
  rw [H.sum,H.tight] at hh
  have h₁:=(S.val_hull _).mp X.2.2 g
  rw [val_reflect] at h₁
  have hx:(S.sl k x:ℝ)≤S.floors p k:=by exact_mod_cast X.le k
  have hg:(S.sl g x:ℝ)=1-0-(S.sl k x:ℝ)+c*S.floors p h+d':=by exact_mod_cast eq
  linarith only [hg,hx,h₁,hh]

end Triangle

end Oda.Concrete.Smooth

