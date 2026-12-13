import M250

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

omit [Fintype I] in
theorem slip (A:S.Team z i B N T X) (ha:a=1) (hb:b=1) (hc:c= -1)
    (h₁:0<dial P x₀ x₁ q 0) (h₂:2*dial P x₀ x₁ q 0≤1)
    (h₃:2*drift n x₀ x₁ (asTone q)≤ -1)
    (h₄:dial P x₀ x₁ p 0≤1+dial P x₀ x₁ q 0):False:=by
  have e:=dial_low P x₀ x₁ q
  have f:=dial_low P x₀ x₁ p
  have k:0≤((t-n x₀:ℤ):ℝ):=Int.cast_nonneg (sub_nonneg.mpr C.left.e)
  have g:0<((q x₀-q (X P.a):ℤ):ℝ):=by
    linarith only [e,h₁,mul_nonpos_of_nonneg_of_nonpos k
      (show drift n x₀ x₁ (asTone q)≤0 by linarith only [h₃])]
  have h:1≤((q x₀-q (X P.a):ℤ):ℝ):=by
    exact_mod_cast (show 1≤q x₀-q (X P.a) from Int.cast_pos.mp g)
  have hk:0<((t-n x₀:ℤ):ℝ):=by
    by_contra! hn;rw[le_antisymm hn k,zero_mul,sub_zero] at e
    linarith only [e,h₂,h]
  have h':((q x₀-q (X P.a):ℤ):ℝ)+(↑(t-n x₀:ℤ):ℝ)+1≤((p x₀-p (X P.a):ℤ):ℝ):=by
    exact_mod_cast L.ramp A ha hb C.left.lo.1 C.left.e (Int.cast_pos.mp g)
  have h₅:drift n x₀ x₁ (asTone p)+1≤drift n x₀ x₁ (asTone q):=by
    apply le_of_mul_le_mul_left _ hk
    linarith only [e,f,h₄,h']
  apply L.upper_corner C.left A hc <;> rw[dial_one] <;> linarith only [h₃,h₂,h₄,h₅]

end Road

end Oda.Concrete.Smooth

