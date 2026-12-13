import M225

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

structure Road (S:Smooth V I) (i:I) {α:Type*} (B:α→Bool) {X:α→L4} {n m:L4→+ℤ} {t s:ℤ}
    (P:Pane X n t) (Q:Pane X m s) (ξ:Bool) (p q u w:L4→+ℤ) (a b c d:ℤ) : Prop
    extends S.Lines i B P Q ξ p q u w where
  pos:0<a
  xe:p P.e=a
  xf:p P.f=b
  ye:q Q.e=a
  yf:q Q.f=c
  ue:u Q.e= -b
  uf:u Q.f= -d
  we:w P.e= -c
  wf:w P.f= -d
  det:b*c-a*d=1
  bn:b≠0
  cn:c≠0
  fork:d≠0 ∨ (b=1 ∧ c=1)

theorem Curb.road [Fintype α] (L:Curb B P Q ξ) (A:S.Eight z i B N T X) (R:S.Outside z i):
    ∃ (P':Pane X n t) (Q':Pane X m s) (p q u w:L4→+ℤ) (a b c d:ℤ),
      S.Road i B P' Q' ξ p q u w a b c d:=by
  obtain ⟨P,Q,p,q,u,w,K,h,g⟩:=L.orient A.toTeam R
  have e:=K.matched h g
  have ha:=lt_of_le_of_ne h (K.nonzero A.toTeam R).symm
  obtain ⟨h₁,h₂,h₃,h₄⟩:=K.chart e ha
  have J:=(A.even R).1
  refine ⟨P,Q,p,q,u,w,p P.e,p P.f,q Q.f,-u Q.f,K,ha,rfl,rfl,e.symm,rfl,h₁,
    (neg_neg _).symm,h₂,by rw[neg_neg,h₃],by linarith only [h₄],
    K.wide J ha,K.mirror.wide J (e ▸ ha),?_⟩
  by_cases hu:u Q.f=0
  · right
    rw[hu,mul_zero,add_zero] at h₄
    rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right
        (show IsUnit (p P.f*q Q.f) by rw[h₄];exact isUnit_one)) with h|h
    · rw[h,mul_one] at h₄;exact ⟨h₄,h⟩
    exact False.elim (K.bad A.toTeam R hu h)
  exact .inl (neg_ne_zero.mpr hu)

end Oda.Concrete.Smooth

