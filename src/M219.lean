import M218

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}
namespace Lines
variable (L:S.Lines i B P Q ξ p q u w)
include L
omit [Fintype I]

theorem mirror:S.Lines i B Q P (!ξ) q p w u:=⟨L.L.mirror,L.top,L.bot⟩

theorem on_plane (f:L4→+ℤ) (hx:S.row i x=0) (he:n x=0):
    f x=u x*f P.e + q x*f P.f:=by
  have h:=L.bot.expand _ hx;rw[he,zero_smul,add_zero] at h
  exact (congrArg f h).trans (by simp only[map_add,map_zsmul];simp)

theorem cross (f:L4→+ℤ):f Q.e=u Q.e*f P.e + q Q.e*f P.f:=
  L.on_plane f L.top.re L.L.horiz.1

theorem cross' (f:L4→+ℤ):f Q.f=u Q.f*f P.e + q Q.f*f P.f:=
  L.on_plane f L.top.rf L.L.horiz.2

theorem path :p (X P.a)=p (X Q.a) ∧ q (X P.a)=q (X Q.a):=by
  have h:=L.top.wg;have k:=L.bot.wg;rw[map_sub] at h k;omega

theorem adjust (f:L4→+ℤ) (hx:S.row i x=0):
    f x=u x*f P.e + q x*f P.f+n x*f (X Q.a-X P.a):=by
  exact (congrArg f (L.bot.expand _ hx)).trans (by simp only[map_add,map_zsmul];simp)

theorem top_slide (hx:S.row i x=0) :
    p x=u x*p P.e + q x*p P.f:=by
  have h:=L.adjust p hx;rw[map_sub,L.path.1,sub_self,mul_zero,add_zero] at h;exact h

end Lines

end Oda.Concrete.Smooth

