import M261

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
theorem upper_wedge (A:S.Team z i B N T X) (H:S.March z i ξ n t F x y)
    (he:dial P x y (n+u) 1≤0): (a:ℝ)<dial P x y q 1:=by
  let f:=N Q.b
  have hb:B Q.b=ξ:=by simpa using L.L.high.2.1
  have ha:0<f Q.e:=by rw[Pane.e,map_sub];exact sub_pos.mpr (A.below Q.block.ab)
  have h₁:f P.f<0:=by
    have e:=L.toLines.cross' f;rw[L.uf,L.yf] at e
    have g:=A.below Q.block.bd.symm
    rw[Q.d_eq,map_add,map_add,Pane.e,map_sub] at g
    change f (X Q.a)+(f (X Q.b)-f (X Q.a))+f Q.f <f (X Q.b) at g
    linarith only[e,g]
  have h₂:f P.e<0:=by
    have e:=L.toLines.cross f;rw[L.ue,L.ye] at e
    linarith only [ha,e,mul_nonpos_of_nonneg_of_nonpos L.pos.le h₁.le]
  have e:=H.strict A P _ hb (r:=1) zero_le_one le_rfl
  rw[H.frame A L.bot,←Int.cast_sub,←map_sub,
    show X Q.b-X P.a=Q.e+(X Q.a-X P.a) by rw[Pane.e];abel,map_add,
    L.toLines.cross,L.ue,L.ye] at e
  rw[H.up_axis] at he
  push_cast at e
  by_contra! hn
  linarith only [e,mul_le_mul_of_nonpos_left he (Int.cast_nonpos.mpr h₂.le : (f P.e:ℝ)≤0),
    mul_le_mul_of_nonpos_left hn (Int.cast_nonpos.mpr h₁.le : (f P.f:ℝ)≤0)]

end Road

end Oda.Concrete.Smooth

