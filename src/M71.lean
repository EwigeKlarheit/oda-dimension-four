import M70

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

structure Rounded (P:Pane X n t) (x y:L4) (m r s:ℤ) : Prop where
  size : 0<m
  one : 0≤r ∧ r<m
  two : 0≤s ∧ s<m
  eq : m • y=x + (m-1) • X P.a + r • P.e + s • P.f

theorem Pane.roof {q:ℤ} (P:Pane X n t) (p:L4→+ℤ) (h:∀a,p (X a)≤q) :
    p (X P.a)+max 0 (p P.e)+max 0 (p P.f)≤q:=by
  have ha:=h P.a;have hb:=h P.b;have hc:=h P.c
  have hd:=h P.d;rw[P.d_eq,map_add,map_add] at hd
  have he:p P.e=p (X P.b)-p (X P.a):=map_sub _ _ _
  have hf:p P.f=p (X P.c)-p (X P.a):=map_sub _ _ _
  omega

theorem Rounded.below {P:Pane X n t} {m r s q:ℤ} (F:Rounded P x y m r s) (p:L4→+ℤ)
    (h:∀a,p (X a)≤q) (hx:p x<q) : p y<q:=by
  have he:=congrArg p F.eq
  simp only [map_add,map_zsmul] at he
  simp only [zsmul_eq_mul,Int.cast_id] at he
  have hr:= segment_le (a:=p P.e) F.one.1 (show r≤m-1 from by have :=F.one.2;omega)
  have hs:= segment_le (a:=p P.f) F.two.1 (show s≤m-1 from by have :=F.two.2;omega)
  have hh:=mul_le_mul_of_nonneg_left (P.roof p h) (sub_nonneg.mpr (show 1≤m by have :=F.size;omega))
  apply (mul_lt_mul_iff_right₀ F.size).mp
  linarith only [he,hr,hs,hh,hx]

end Oda.Concrete.Smooth

