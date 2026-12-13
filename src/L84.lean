import L83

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

namespace Peak
variable (P:S.Peak v w u i j h k l n b)
include P

theorem tilt {p:R4} (H:S.InnerRim i j p)
    (A:S.Triangle v y₁ y₂ i j g h k 1 c d') (hc:0<c) (hd:d'=0) :
    S.Receive i j p:=by
  obtain ⟨hn,X,U⟩:=P.rise A hc
  obtain ⟨_,_,T⟩:=P.right.swap.recover_triangle (g:=g) (c:=c) (d':=0)
    (fun x=>by rw [A.plane,hd];ring)
  have Y:S.Pos i j h k 1 1 1 b:=by
    obtain ⟨x,hx,xi,xj,xh,xl⟩:=T.one_cost (t:=1) (s:=1) (by omega) (by omega) (by omega)
    have eq:=P.slack x
    rw [xi,xj,xh,xl] at eq
    exact ⟨x,hx,xi,xj,xh,by linarith only [eq]⟩
  obtain ⟨hh,hk,hl,hp⟩:=P.pieces H
  have vr(r) (hr:S.level r v=0):S.val (p-embed v.val) r=S.pack p r:=by
    rw [val_reflect,show S.sl r v=0 from hr,Int.cast_zero,sub_zero]
  subst n
  push_cast at hp
  refine ⟨v,⟨one_site.mpr (vertex v),P.base.i0,P.base.j0⟩,
    P.base.real_strip (t:=1) (s:=1) (a:=1) (b:=1+b) (m:=1+b) (n:= -1)
    ?_ ?_ ?_ ?_ ?_ ?_ U ?_ X ?_⟩
  · rw [vr i P.base.i0,H.sum,Int.cast_one]
  · rw [vr j P.base.j0,H.tight,Int.cast_one]
  · rw [vr h P.base.h0,Int.cast_one];exact hh
  · rw [vr h P.base.h0];push_cast;linarith only [hl,hk,hp]
  · rw [vr k P.base.k0];linarith only [hk]
  · rw [vr k P.base.k0,vr h P.base.h0];push_cast;linarith only [hp,hl]
  · convert Y using 1;ring
  simpa using X

end Peak

end Oda.Concrete.Smooth

