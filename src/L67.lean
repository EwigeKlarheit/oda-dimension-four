import L66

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

theorem cut_covered {p:R4} (H:S.InnerRim i j p) (hc:0<c)
    (bad:¬ S.Pos i j h k 1 0 2 0) (bad':¬ S.Pos i j h k 1 0 2 1) :
    S.Receive i j p:=by
  obtain ⟨hh,hk,hg,he⟩:=T.bundle H
  obtain ⟨w,l,b,U,X⟩:=T.clear_cut hc bad bad'
  have eq:=U.sum p
  rw [H.sum,H.tight] at eq
  push_cast at eq
  have hi:=H.inside _ U.top.rotate.flank
  have hb:1≤1+b:=by
    exact_mod_cast (show (1:ℝ)≤1+b by linarith only [hh,eq,hi])
  have Y:=T.both_end hc U X
  have ha:=T.low_edge hc hb X
  have ha':=T.reverse_end (T.pivot.low_edge hc hb Y)
  have vr(l) (hl:S.level l v=0):S.val (p-embed v.val) l=S.pack p l:=by
    rw [val_reflect,show S.sl l v=0 from hl,Int.cast_zero,sub_zero]
  refine ⟨v,⟨one_site.mpr (vertex v),T.frame.i0,T.frame.j0⟩,
    T.frame.real_strip (t:=1) (s:=1) (a:=1) (b:=1+b) (m:=d') (n:=c)
    ?_ ?_ ?_ ?_ ?_ ?_ ha ha' X (T.reverse_end Y)⟩
  · rw [vr _ T.frame.i0,H.sum,Int.cast_one]
  · rw [vr _ T.frame.j0,H.tight,Int.cast_one]
  · rw [vr _ T.frame.h0,Int.cast_one];exact hh
  · rw [vr _ T.frame.h0];push_cast;linarith only [eq,hi]
  · rw [vr _ T.frame.k0];linarith only [hk]
  rw [vr _ T.frame.k0,vr _ T.frame.h0];linarith only [he,hg]

theorem wide_end (hc:0<c) (bad:¬ S.Pos i j h k 1 0 2 1)
    (ok:S.Pos i j h k 1 0 2 0) : False:=by
  have no (m:ℤ) (hm:m=0 ∨ m=1) (Y:S.Pos i j h g 1 0 2 m) : False:=by
    obtain ⟨x,hx,xi,xj,xh,xg⟩:=Y
    have he:=T.plane x
    rw [xi,xj,xh,xg,mul_zero] at he
    exact bad (T.frame.swap.along_h ok.swap ⟨_,hx,xi,xj,rfl,xh⟩ (by omega) (by omega)).swap
  obtain ⟨_,_,_,U,_⟩:=T.pivot.clear_cut hc (no _ (.inl rfl)) (no _ (.inr rfl))
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=ok
  have :=U.lower (show S.Pos i j h g 1 0 2 (S.sl g x) from ⟨x,hx,xi,xj,xh,rfl⟩)
  linarith

end Triangle

end Oda.Concrete.Smooth

