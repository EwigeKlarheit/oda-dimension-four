import L55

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

theorem point_covered {p:R4} (R:S.InnerRim i j p) (hc:c= -1) :
    ∃ x∈S.plank i j 0 0,p-embed x∈hull V:=by
  obtain ⟨hh,hk,hg,he⟩:=T.bundle R
  rw [hc,Int.cast_neg,Int.cast_one,neg_one_mul] at he
  have hd:0≤d':=by
    exact_mod_cast (show (0:ℝ)≤d' by linarith only [hh,hg,hk,he])
  obtain ⟨_,_,U⟩:=T.shifted hc
  have X:=T.across hd
  have Y:=(U.across hd).swap
  refine ⟨v,⟨one_site.mpr (vertex v),T.base.i0,T.base.k0⟩,?_⟩
  have vr(l) (hl:S.level l v=0):S.val (p-embed v.val) l=S.pack p l:=by
    rw [val_reflect,show S.sl l v=0 from hl,Int.cast_zero,sub_zero]
  apply T.frame.real_strip (t:=1) (s:=1) (a:=0) (b:=d') (m:=d') (n:= -1)
  · rw [vr _ T.base.i0,R.sum,Int.cast_one]
  · rw [vr _ T.base.k0,R.tight,Int.cast_one]
  · rw [vr _ T.base.h0,Int.cast_zero];linarith only [hh]
  · rw [vr _ T.base.h0];linarith only [hk,hg,he]
  · rw [vr _ T.base.j0];linarith only [hk]
  · rw [vr _ T.base.j0,vr _ T.base.h0,Int.cast_neg,Int.cast_one];linarith only [he,hg]
  · exact T.bridge hd
  · simpa using X
  · exact Y
  simpa using Y

end Triangle

end Oda.Concrete.Smooth

