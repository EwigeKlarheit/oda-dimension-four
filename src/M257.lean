import M256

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
namespace Road
variable (L:S.Road i B P Q ξ p q u w a 1 1 0)
include L

omit [Fintype I]
theorem wedge (A:S.Team z i B N T X) (hx:S.Zone z i ξ (embed x)) (he:n x≤t):
    N P.c P.e*((n+u) x-(n+u) (X P.a))+
    N P.c P.f*(q x-q (X P.a)-a*(n x-t)-1)<0:=by
  have h:=L.toLines.adjust (N P.c) (site_plane (P:=P) A hx)
  rw[map_sub,map_sub,map_sub,map_sub,map_sub,P.block.one] at h
  have f:=L.toLines.cross (N P.c)
  have g:=L.toLines.cross' (N P.c)
  rw[L.ue,L.ye] at f;rw[L.uf,L.yf] at g
  have b:=(A.hit Q.d).le P.c
  have e:=(A.valid P.c).site (x:=x) (by rw[L.L.low.2.2.1];exact hx)
  rw[←(A.hit P.c).eq,show X P.c=X P.a+P.f by rw[Pane.f];abel,map_add] at b e
  rw[Q.d_eq,map_add,map_add,f,g] at b
  simp only[AddMonoidHom.add_apply,P.block.one]
  linarith only [e,h,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr he)]

theorem wedge_real (A:S.Team z i B N T X) (hx:S.Zone z i ξ (embed x)) (he:n x≤t)
    (hr:r≤a)
    (hf:1≤(q x:ℝ)-q (X P.a)-ρ*(((n+u) x:ℝ)-(n+u) (X P.a))-r*((n x:ℝ)-t)):
    ((N P.c P.e:ℝ)+N P.c P.f*ρ)*(((n+u) x:ℝ)-(n+u) (X P.a))<0:=by
  have h:=L.wedge A hx he
  have h' : (N P.c P.e:ℝ)*(((n+u) x:ℝ)-(n+u) (X P.a))+
    (N P.c P.f:ℝ)*(q x-q (X P.a)-(a:ℝ)*(n x-t)-1)<0:=by exact_mod_cast h
  have b:=mul_le_mul_of_nonpos_right hr (sub_nonpos.mpr (Int.cast_le.mpr he:(n x:ℝ)≤t))
  have k:ρ*(((n+u) x:ℝ)-(n+u) (X P.a))≤(q x:ℝ)-q (X P.a)-(a:ℝ)*(n x-t)-1:=
    by linarith only [hf,b]
  linarith only [h',mul_le_mul_of_nonneg_left k (Int.cast_nonneg (A.side P).2.1.le :
    0≤(N P.c P.f:ℝ))]

end Road

end Oda.Concrete.Smooth

