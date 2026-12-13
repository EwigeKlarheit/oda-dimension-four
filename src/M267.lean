import M266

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
variable {δ:Bool} (H:S.March z i δ n t F x y)
theorem drift_s :
    drift n x y (asTone (n+twirl n (X Q.d-X P.d) u))= -drift n x y (asTone (n+u)):=by
  have e:=L.reverse_s x
  have f:=L.reverse_s y
  rw[drift_eq,drift_eq,←neg_div,asTone_at,asTone_at,asTone_at,asTone_at]
  congr 1
  exact_mod_cast (show (n+twirl n (X Q.d-X P.d) u) y-
    (n+twirl n (X Q.d-X P.d) u) x= -((n+u) y-(n+u) x) by omega)

include H
theorem drift_y :
    drift n x y (asTone (twirl n (X Q.d-X P.d) q))=(a:ℝ)-drift n x y (asTone q):=by
  rw[drift_row q (H.e.trans_lt H.f),L.tilt,add_sub_cancel_right]

end Road

end Oda.Concrete.Smooth

