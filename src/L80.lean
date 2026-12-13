import L79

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

variable {u:V}

structure Peak (S:Smooth V I) (v w u:V) (i j h k l:I) (n b:ℤ) : Prop where
  base : S.Board v i j h k
  left : S.Board w i j l k
  right : S.Board u i j l h
  width : 1≤n
  slack : ∀x,S.sl h x+S.sl k x+S.sl l x=n+(1-n)*S.sl i x+b*S.sl j x
  sum : ∀p,S.pack p h+S.pack p k+S.pack p l=2*n+(1-(n:ℝ))*S.pack p i+b*S.pack p j

theorem Pyramid.peak (Y:S.Pyramid v w u i j h k l n b): S.Peak v w u i j h k l n b:=
  ⟨Y.cap.base,Y.cap.top,Y.right,Y.cap.width,fun x=>by rw [Y.cap.eq];ring,
    fun p=>by rw [Y.cap.sum];push_cast;ring⟩

namespace Peak
variable (P:S.Peak v w u i j h k l n b)
include P

omit [Fintype I] in
theorem swap : S.Peak v u w i j k h l n b:=⟨P.base.swap,P.right,P.left,P.width,
  fun x=>by linarith only [P.slack x],fun p=>by linarith only [P.sum p]⟩

omit [Fintype I] in
theorem turn : S.Peak w v u i j l k h n b:=⟨P.left,P.base,P.right.swap,P.width,
  fun x=>by linarith only [P.slack x],fun p=>by linarith only [P.sum p]⟩

theorem size (R:S.Outside z i) (ht:S.Tall i): 1≤b:=by
  obtain ⟨x,hx,xi,xh⟩:=R.high_flank ht P.base.rotate.flank
  have he:=P.slack x
  rw [xi,mul_one] at he
  by_contra! H
  linarith only [xh,he,(S.sl_iff _).mp hx l,(S.sl_iff _).mp hx k,
    mul_nonpos_of_nonpos_of_nonneg (show b≤0 by omega) ((S.sl_iff _).mp hx j)]

omit [Fintype I] in
theorem pieces {p:R4} (H:S.InnerRim i j p) :
    1≤S.pack p h ∧ 1≤S.pack p k ∧ 1≤S.pack p l ∧
      S.pack p h+S.pack p k+S.pack p l=n+1+(b:ℝ) :=
  ⟨H.inside _ P.base.rotate.flank,H.inside _ P.base.swap.rotate.flank,H.inside _ P.left.rotate.flank,
    by rw [P.sum,H.sum,H.tight];ring⟩

end Peak

end Oda.Concrete.Smooth

