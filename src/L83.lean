import L82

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

theorem double {p:R4} (H:S.InnerRim i j p)
    (A:S.Triangle v y₁ y₂ i j g h k 1 c d') (hc:0<c) (hd:0<d') :
    S.Receive i j p:=by
  obtain ⟨hn,X,U⟩:=P.rise A hc
  obtain ⟨_,Y,W⟩:=P.swap.rise A.swap hd
  obtain ⟨hh,hk,hl,hp⟩:=P.pieces H
  have vr(r) (hr:S.level r v=0):S.val (p-embed v.val) r=S.pack p r:=by
    rw [val_reflect,show S.sl r v=0 from hr,Int.cast_zero,sub_zero]
  have hl':S.val (p-embed v.val) l=S.pack p l-n:=by
    have hv:=P.slack v
    rw [show S.sl i v=0 from P.base.i0,show S.sl j v=0 from P.base.j0,
      show S.sl h v=0 from P.base.h0,show S.sl k v=0 from P.base.k0] at hv
    rw [val_reflect,show S.sl l v=n by linarith only [hv]]
  subst n
  push_cast at hp hl'
  refine ⟨v,⟨one_site.mpr (vertex v),P.base.i0,P.base.j0⟩,
    P.left.real_strip (t:=1) (s:=1) (a:=0) (b:=b) (m:=1+b) (n:= -1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [vr i P.base.i0,H.sum,Int.cast_one]
  · rw [vr j P.base.j0,H.tight,Int.cast_one]
  · rw [hl',Int.cast_zero];linarith only [hl]
  · rw [hl'];linarith only [hh,hk,hp]
  · rw [vr k P.base.k0];linarith only [hk]
  · rw [vr k P.base.k0,hl'];push_cast;linarith only [hp,hh]
  · simpa using P.front X
  · simpa using P.front Y.swap
  · simpa using P.front U
  simpa using P.front W.swap

end Peak

end Oda.Concrete.Smooth

