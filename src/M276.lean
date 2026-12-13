import M275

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
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}

theorem not_unit_jump {a b p q u w:ℤ} (h₁:0<p*q) (h₂:u*w<0)
    (e:a*p+b*u=0) (f:a*q+b*w=1) :False:=by
  have ha:a≠0:=by
    intro h;rw[h,zero_mul,zero_add] at e f
    have u₁:= (mul_eq_zero.mp e).resolve_right (left_ne_zero_of_mul h₂.ne)
    rw[u₁,zero_mul] at f;omega
  have hb:b≠0:=by
    intro h;rw[h,zero_mul,add_zero] at e f
    have u₁:= (mul_eq_zero.mp e).resolve_right (left_ne_zero_of_mul h₁.ne')
    rw[u₁,zero_mul] at f;omega
  have hn:0<(a*p)*(a*q):=by linarith only [mul_pos (sq_pos_of_ne_zero ha) h₁]
  have hj:0<(a*p)*(b*w):=by
    rw[show a*p= -(b*u) by linarith only [e]]
    linarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) h₂]
  have h:0<a*p:=by linarith only [hn,hj,congrArg ((a*p)*·) f]
  have l:=pos_of_mul_pos_right hn h.le
  have k:=pos_of_mul_pos_right hj h.le
  omega

variable {k:I}
theorem Roof.flat_row {Q U G:Tone} (D:S.Roof v i j h k Q)
    (hx:Turns (S.deck i 0) U r Q) (hy:Turns (S.deck i 1) U s' Q)
    (A:Orders (crown (S.deck i 0) Q) U r G) (E:Orders (crown (S.deck i 1) Q) U s' (-G))
    (hr:S.row i x=0) (hf:Q x=0):S.row j x=0:=by
  have e:=D.pitch Q (v.val+x)
  rw[map_add,hf,add_zero,S.sl_add,S.sl_add,hr,show S.sl i v=0 from D.i0,
    show S.sl j v=0 from D.j0,D.angle hx hy A E,D.swap.angle hx hy A E] at e
  by_contra h
  have g:(S.row j x:ℝ)*Q (S.step v j)≠0:=mul_ne_zero (by exact_mod_cast h) D.down.ne
  push_cast at e
  exact g (by linarith only [e])

end Oda.Concrete.Smooth

