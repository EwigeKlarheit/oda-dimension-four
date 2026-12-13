import M258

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
variable (D:Focus n u q ρ r F)
include D

omit [Fintype I]

theorem refocus :
    Focus n (twirl n (X Q.d-X P.d) u) (twirl n (X Q.d-X P.d) q) ρ (a-r) (-F):=by
  have e:u (X Q.d-X P.d)= -2:=by
    have h:=L.bot.ug
    rw[map_sub] at h
    rw[map_sub,Q.d_eq,P.d_eq,map_add,map_add,map_add,map_add,L.ue,L.uf,L.bot.ue,L.bot.uf]
    omega
  intro x
  rw[AddMonoidHom.neg_apply,D.eval,twirl_at,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
     twirl_at,e,L.tilt]
  push_cast;ring

theorem horizontal : F P.e= -ρ ∧ F P.f=1 ∧ F Q.e=a+ρ ∧ F Q.f=1 ∧
    F (X Q.a)-F (X P.a)= -ρ-r:=by
  have h:=L.bot.ug;rw[map_sub,sub_eq_zero] at h
  simp only [D.eval,L.bot.we,L.bot.wf,AddMonoidHom.add_apply,L.bot.ne,L.bot.nf,L.bot.ue,L.bot.uf,
    L.yf,L.ye,L.ue,L.uf,L.L.horiz.1,L.L.horiz.2,L.L.height,P.block.one,h,L.toLines.path.2]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem audible:S.Loud i F:=
  ⟨P.f,L.bot.rf,by rw[(L.horizontal D).2.1];norm_num⟩

end Road

end Oda.Concrete.Smooth

