import M233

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

def lipFlag (a c:ℤ) : ℤ:=if upper a c=lower a c then 1 else 0
def maxTilt (a c:ℤ) := 2*upper a c-2+lipFlag a c
def minTilt (a c:ℤ) := 2*lower a c-lipFlag a c

theorem tilt_sum (a c:ℤ):maxTilt a c+minTilt a c=2*(a+c-1):=by
  unfold maxTilt minTilt;have :=upper_lower a c;omega
theorem tilt_le (a c:ℤ):minTilt a c≤maxTilt a c:=by
  have :=lower_le a c;unfold maxTilt minTilt lipFlag;split <;> omega
theorem lip_bounds (a c:ℤ):0≤lipFlag a c ∧ lipFlag a c≤1:=by unfold lipFlag;split <;> omega

omit [Fintype I] in
theorem Road.y_low (L:S.Road i B P Q ξ p q u w a b c d) (A:S.Team z i B N T X)
    (hd:d≠0) (hx:S.Zone z i ξ (embed x)) (he:n x≤t):
    2*(q x-q (X P.a))≤lipFlag a c+maxTilt a c*(n x-t):=by
  have H:=L.window A hx (sub_nonneg.mpr he) (by omega)
  unfold maxTilt lipFlag;split
  next g=>linarith only [H.half A L.pos L.bn hd L.det g]
  next=>linarith only [H.cap A L.pos L.bn hd]

omit [Fintype I] in
theorem Road.y_high (L:S.Road i B P Q ξ p q u w a b c d) (A:S.Team z i B N T X)
    (hd:d≠0) (hx:S.Zone z i (!ξ) (embed x)) (he:n x≤t):
    2-lipFlag a c+minTilt a c*(n x-t)≤2*(q x-q (X P.a)):=by
  have e:=L.reflect.y_low A hd hx he
  rw[L.reverse_y] at e
  linarith only [e,congrArg (fun y=>y*(n x-t)) (tilt_sum a c)]

end Oda.Concrete.Smooth

