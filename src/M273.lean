import M272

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

theorem north [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (C:Rise (S.RingSites z i ξ) (asTone n) (t:ℝ))
    (E:Rise (S.RingSites z i (!ξ)) (asTone n) (t:ℝ)):
    ∃ρ:ℝ,0≤ρ ∧ ∃F:Tone, (∀x,F x=q x-ρ*(n+u) x) ∧ C.slope F+E.slope (-F)<0:=by
  obtain ⟨h,hh,k⟩:=L.polar A R
  let F:=tip (asTone q) (asTone (n+u)) (-h)
  have H(x:L4):F x=q x-h*(n+u) x:=by unfold F;rw[tip_at,asTone_at,asTone_at];ring
  refine ⟨h,hh,F,H,?_⟩
  have e:=k (tip F (asTone n) (C.slope F)) (-tip (-F) (asTone n) (E.slope (-F)))
    (-C.slope F) (E.slope (-F)) (by intro x;rw[tip_at,H,asTone_at];ring)
    (by intro x;rw[AddMonoidHom.neg_apply,tip_at,AddMonoidHom.neg_apply,H,asTone_at];ring)
    (C.cross _) (by rw[neg_neg];exact E.cross _)
  linarith only [e]

theorem south [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (C:Rise (S.RingSites z i ξ) (asTone n) (t:ℝ))
    (E:Rise (S.RingSites z i (!ξ)) (asTone n) (t:ℝ)):
    ∃ρ:ℝ,0≤ρ ∧ ∃F:Tone, (∀x,F x= -(p x:ℝ)+ρ*(m+w) x) ∧ 0<C.slope F+E.slope (-F):=by
  obtain ⟨h,hh,k⟩:=L.mirror.polar A R
  let F:=tip (-asTone p) (asTone (m+w)) h
  have H(x:L4):F x= -(p x:ℝ)+h*(m+w) x:=by
    unfold F;rw[tip_at,AddMonoidHom.neg_apply,asTone_at,asTone_at]
  refine ⟨h,hh,F,H,?_⟩
  have e:=k (tip (-F) (asTone n) (E.slope (-F))) (-tip F (asTone n) (C.slope F))
    (E.slope (-F)) (-C.slope F) (by intro x;rw[tip_at,AddMonoidHom.neg_apply,H,asTone_at,
      show m x= -n x by simp[L.L.row],Int.cast_neg];ring)
    (by intro x;rw[AddMonoidHom.neg_apply,tip_at,H,asTone_at,
      show m x= -n x by simp[L.L.row],Int.cast_neg];ring)
    (RingChange.back (E.cross _) L.L.row L.L.base)
    (by rw[neg_neg,Bool.not_not];exact RingChange.back (C.cross _) L.L.row L.L.base)
  linarith only [e]

end Road

end Oda.Concrete.Smooth

