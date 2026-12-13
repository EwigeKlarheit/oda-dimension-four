import M257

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

def Focus (n u q:L4→+ℤ) (ρ r:ℝ) (F:Tone):Prop:=
  ∀x,F x=q x-ρ*(n+u) x-r*n x

variable (D:Focus n u q ρ r F)
include D
theorem Focus.eval(x:L4):F x=q x-ρ*(n+u) x-r*n x:=D x

theorem Focus.delta (P:Pane X n t) (x:L4):
    F x-F (X P.a)=(q x:ℝ)-q (X P.a)-ρ*(((n+u) x:ℝ)-(n+u) (X P.a))-r*((n x:ℝ)-t):=by
  rw[D.eval,D.eval,P.block.one];ring

theorem Focus.dial_ray (P:Pane X n t) (x y:L4) (k:ℝ):
    reachAt n t x y F k-F (X P.a)=
      dial P x y q k-ρ*dial P x y (n+u) k-r*
       (reachAt n t x y (asTone n) k-t):=by
  simp only [dial,reachAt,drift_eq,asTone_at,D.eval,P.block.one];ring

omit [Fintype I] in
theorem Focus.drift_ray {δ:Bool} (A:S.March z i δ n t F x y) :
    drift n x y F=drift n x y (asTone q)-ρ*drift n x y (asTone (n+u))-r:=by
  have e:=A.wid.ne'
  simp only [drift_eq,D.eval,asTone_at];field_simp;ring

end Oda.Concrete.Smooth

