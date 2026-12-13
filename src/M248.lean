import M247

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
variable (C:S.Course z i ξ n m t s F x₀ x₁ y₀ y₁ p q ρ)
include C

variable (A:S.Team z i B N T X) (hd:d≠0)
include A hd
omit [Fintype I]

theorem takeoff (he:(lipFlag a c:ℝ)<2*dial P x₀ x₁ q 0):
    (maxTilt a c:ℝ)<2*drift n x₀ x₁ (asTone q):=by
  have h:=L.y_low A hd C.left.lo.1 C.left.e
  have e:2*((q x₀:ℝ)-q (X P.a))≤(lipFlag a c:ℝ)+maxTilt a c*(n x₀-(t:ℝ)):=by exact_mod_cast h
  rw[dial_at] at he
  have g:(n x₀:ℝ)≤t:=Int.cast_le.mpr C.left.e
  by_contra! hn
  linarith only [he,e,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr g)]

theorem land (he:2*drift m y₀ y₁ (asTone q)< -(maxTilt a c:ℝ)):
    (upper a c:ℝ)<dial Q y₀ y₁ q 0:=by
  have h:=L.y_high A hd C.right.hi.1 ((L.L.low_high _).mpr C.right.f)
  have e:2-(lipFlag a c:ℝ)+minTilt a c*(n y₁-(t:ℝ))≤2*((q y₁:ℝ)-q (X P.a)):=by exact_mod_cast h
  have f: (minTilt a c:ℝ)≤maxTilt a c:=Int.cast_le.mpr (tilt_le a c)
  have g: (n y₁:ℝ)≤t:=Int.cast_le.mpr ((L.L.low_high _).mpr C.right.f)
  rw[dial,C.right.seek,asTone_at,←L.toLines.path.2,show (m y₁:ℝ)-s-0=(t:ℝ)+1-n y₁ by rw[C.row,C.base,AddMonoidHom.neg_apply];push_cast;ring]
  have j:(maxTilt a c:ℝ)=2*upper a c-2+lipFlag a c:=by unfold maxTilt;push_cast;rfl
  linarith only [e,he,j,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr
    (show 2*drift m y₀ y₁ (asTone q)≤ -(minTilt a c:ℝ) by linarith only [he,f]))]

theorem vault (he:(lipFlag a c:ℝ)<2*dial P x₀ x₁ q 0):
    (upper a c:ℝ)<dial Q y₀ y₁ q 0:=by
  apply L.land C A hd
  linarith only [L.takeoff C A hd he,C.dy]

end Road

end Oda.Concrete.Smooth

