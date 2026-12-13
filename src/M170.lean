import M169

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

structure Links (P:Pane X n t) (Q:Pane X m s) (a b c d:ℤ):Prop where
  col₁ : ∀r:L4→+ℤ,r Q.e= -a*r P.e-b*r P.f
  col₂ : ∀r:L4→+ℤ,r Q.f= c*r P.e+d*r P.f
  det : b*c-a*d=1

namespace Links
variable (H:Links P Q a b c d)
include H

theorem inverse₁ (r:L4→+ℤ):r P.e=d*r Q.e+b*r Q.f:=by
  rw[H.col₁,H.col₂]
  linarith only [congrArg (r P.e*·) H.det]
theorem inverse₂ (r:L4→+ℤ):r P.f= -c*r Q.e-a*r Q.f:=by
  rw[H.col₁,H.col₂]
  linarith only [congrArg (r P.f*·) H.det]
theorem aligned (U:Direct P p q):Direct Q p q:=by
  unfold Direct at *
  rw [H.col₁,H.col₁,H.col₂,H.col₂]
  linarith only [U,congrArg ((p P.e*q P.f-p P.f*q P.e)*·) H.det]

theorem forward (U:Direct P p q)(h:p P.f*q Q.e<p Q.e*q P.f):0<a:=by
  unfold Direct at U
  rw[H.col₁,H.col₁] at h
  by_contra! hn
  linarith only [h,mul_le_mul_of_nonpos_left U.le hn]
end Links

theorem left_end (P:Pane X n t) : n P.e=0 ∧ n P.f=0:=by
  rw[Pane.e,Pane.f,map_sub,map_sub,P.block.two,P.block.three,P.block.one];omega

theorem Single.swap_eq {l:Bool} (h:P.Single B l):P.swap.Single B l:=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

theorem Stack.pivot {l:Bool} (L:Stack B P Q l):Stack B P.swap Q l:=
  ⟨L.D,L.row,L.base,Single.swap_eq L.low,L.high⟩

theorem Stack.spin {l:Bool} (L:Stack B P Q l):Stack B P Q.swap l:=
  ⟨L.D,L.row,L.base,L.low,Single.swap_eq L.high⟩

end Oda.Concrete.Smooth

