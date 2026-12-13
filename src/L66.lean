import L65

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

theorem clear_cut (hc:0<c) (bad:¬ S.Pos i j h k 1 0 2 0)
    (bad':¬ S.Pos i j h k 1 0 2 1) :
    ∃w:V,∃l b,S.Shelter v w i j h k l 1 0 b 0 ∧ S.Pos i j h k 1 1 (1+b) 0:=by
  obtain ⟨w,l,n,a,b,e,U⟩:=T.frame.shelter
  obtain ⟨hn,ha,he,X⟩:=T.cut_limit hc U bad bad'
  subst n a e
  exact ⟨_,_,_,U,by simpa using U.upper X⟩

theorem both_end (hc:0<c) (U:S.Shelter v w i j h k l 1 0 b 0)
    (X:S.Pos i j h k 1 1 (1+b) 0):
    S.Pos i j h g 1 1 (1+b) 0:=by
  have off (m:ℤ) (Y:S.Pos i j h g 1 0 2 m) : False:=by
    obtain ⟨y,hy,yi,yj,yh,yg⟩:=Y
    have he:=(S.sl_iff _).mp hy l
    rw [U.eq,yi,yj,yh,mul_zero,zero_mul,zero_mul] at he
    omega
  obtain ⟨w',l',r,W,Y⟩:=T.pivot.clear_cut hc (off _) (off _)
  have h₁:=U.lower (T.reverse_end Y)
  have h₂:=W.lower (T.pivot.reverse_end X)
  have eq:b=r:=by linarith only [h₁,h₂]
  rw [eq];exact Y

end Triangle

end Oda.Concrete.Smooth

