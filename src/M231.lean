import M230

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

structure Window (N:α→L4→+ℤ) {X:α→L4} {n:L4→+ℤ} {t:ℤ} (P:Pane X n t)
    (a b c d k Y F:ℤ):Prop where
  k0 :0≤k
  f₀:Fence N P (k+1) Y F
  f₁:Fence N P (k+1) (Y+k*a) (F-k*b)
  f₂:Fence N P (k+1) (Y+k*c) (F-k*d)
  f₃:Fence N P (k+1) (Y+k*(a+c)) (F-k*(b+d))

omit [Fintype I] in
theorem Road.window (L:S.Road i B P Q ξ p q u w a b c d)
    (A:S.Team z i B N T X) (hx:S.Zone z i ξ (embed x)) (hk:0≤k) (he:n x=t-k):
    Window N P a b c d k (q x-q (X P.a)) (u x-u (X P.a)):=by
  have h:=L.bot.ug;rw[map_sub,sub_eq_zero] at h
  have e:=L.toLines.path.2.symm
  have B₁:=L.fence A hx hk he L.L.height
  have B₂:=L.fence A hx hk he (j:=Q.b) (by
    have :=L.L.horiz.1;rw[Pane.e,map_sub] at this;have :=L.L.height;omega)
  have B₃:=L.fence A hx hk he (j:=Q.c) (by
    have :=L.L.horiz.2;rw[Pane.f,map_sub] at this;have :=L.L.height;omega)
  have B₄:=L.fence A hx hk he (j:=Q.d) (by
    rw[Q.d_eq,map_add,map_add,L.L.horiz.1,L.L.horiz.2,L.L.height];omega)
  refine ⟨hk,by simpa[e,h] using B₁,?_,?_,?_⟩
  · rw[show X Q.b=X Q.a+Q.e by rw[Pane.e];abel,map_add,map_add,L.ye,L.ue,e,h] at B₂
    convert B₂ using 1 <;> ring
  · rw[show X Q.c=X Q.a+Q.f by rw[Pane.f];abel,map_add,map_add,L.yf,L.uf,e,h] at B₃
    convert B₃ using 1 <;> ring
  rw[Q.d_eq,map_add,map_add,map_add,map_add,L.ye,L.yf,L.ue,L.uf,e,h] at B₄
  convert B₄ using 1 <;> ring

end Oda.Concrete.Smooth

