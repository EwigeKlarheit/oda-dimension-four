import M236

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
variable (L:S.Road i B P Q ξ p q u w a b c d)
include L

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem red_end (hd:d≠0) (hx:Summit (S.RingSites z i (!ξ)) (-asTone (verge n q a c)) x):
    t<n x:=by
  have h:=A.tone_pair R P.block.ab.symm (L.L.low.2.1.trans L.L.low.1.symm) L.loud.rev
    (by simp only[AddMonoidHom.neg_apply,asTone_at,verge_at]
        have e:=L.bot.we;rw [Pane.e,map_sub] at e
        rw[P.block.one,P.block.two,show q (X P.b)=q (X P.a) by omega])
    (x:=x) (by rw[L.L.low.1];exact hx)
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff,asTone_at,asTone_at,
    Int.cast_lt] at h
  by_contra! he
  have :=L.red A hd hx.1 he;omega

theorem blue_end (hd:d≠0) (hx:Summit (S.RingSites z i ξ) (asTone (verge n q a c)) x):
    t<n x:=by
  by_contra! he
  have lo:=L.blue A hd hx.1 he
  by_cases hc:0<c
  · have f:verge n q a c (X Q.b)<verge n q a c (X Q.d):=by
      rw[Q.d_eq,map_add,map_add,Pane.e,map_sub,verge_at (n:=n) (q:=q) (a:=a) (c:=c) Q.f,
        L.yf,L.L.horiz.2]
      omega
    have g:=A.tone_reach R (a:=Q.b) (b:=Q.d) (F:=asTone (verge n q a c))
      (Int.cast_lt.mpr f) (x:=x) (by rw[L.L.high.2.1,Bool.not_not];exact hx)
    rw[asTone_at,asTone_at,Int.cast_lt] at g
    have h:verge n q a c (X Q.b)=verge n q a c (X P.a)+2*a-minTilt a c:=by
      rw[show X Q.b=X Q.a+Q.e by rw[Pane.e];abel,verge_at,verge_at,map_add,map_add,L.ye,
        L.L.horiz.1,L.L.height,L.toLines.path.2,P.block.one];ring
    have h' :minTilt a c≤2*a:=by
      have e:= (lip_bounds a c).1;unfold minTilt lower upper;rw[if_pos hc.le];omega
    have eq:minTilt a c=2*a:=by omega
    rw[h] at g
    rw[verge_at,verge_at,eq] at lo g
    have hs:0<q x-q (X P.a)-a*(n x-n (X P.a)):=by linarith only [g]
    have hs₁:1≤q x-q (X P.a)-a*(n x-n (X P.a)):=hs
    linarith only [hs₁,lo]
  have h:=A.tone_pair R P.block.cd.symm (L.L.low.2.2.2.trans L.L.low.2.2.1.symm) L.loud
    (by simp only[asTone_at,verge_at]
        rw[P.block.three,P.block.four,P.d_eq,map_add,map_add,L.bot.we,Pane.f,map_sub]
        simp)
    (x:=x) (by rw[L.L.low.2.2.1];exact hx)
  rw[asTone_at,asTone_at,Int.cast_lt] at h
  have hp:=L.bot.wf;rw[Pane.f,map_sub] at hp
  rw[verge_at,P.block.three] at h;rw[verge_at (X P.a),P.block.one] at lo
  omega

end Road

end Oda.Concrete.Smooth

