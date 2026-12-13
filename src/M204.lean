import M203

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

theorem dial_low (P:Pane X n t) (x y:L4) (u:L4→+ℤ) :
    ((u x-u (X P.a):ℤ):ℝ)=dial P x y u 0-((t-n x:ℤ):ℝ)*drift n x y (asTone u):=by
  rw[dial_at,Int.cast_sub,Int.cast_sub];ring

omit [Fintype I] in
theorem March.dial_high (H:S.March z i ξ n t F x y) (P:Pane X n t) (u:L4→+ℤ):
    ((u y-u (X P.a):ℤ):ℝ)=dial P x y u 0+((n y-t:ℤ):ℝ)*drift n x y (asTone u):=by
  rw[dial,H.seek,asTone_at,Int.cast_sub,Int.cast_sub];ring

theorem int_anchored {i u w:ℤ} {x y h f:ℝ}
    (hi:0≤ i) (hx:x<1) (hh:0<h) (hy: -1<y) (hf:f<1)
    (e:(u:ℝ)=x-i*y) (g:(w:ℝ)=h-i*f):u≤ i ∧ -i<w:=by
  have d:(u:ℝ)<(i:ℝ)+1:=by linarith only [e,hx,mul_le_mul_of_nonneg_left hy.le (Int.cast_nonneg hi : (0:ℝ)≤ i)]
  have l: -(i:ℝ)<w:=by linarith only [g,hh,mul_le_mul_of_nonneg_left hf.le (Int.cast_nonneg hi : (0:ℝ)≤ i)]
  have hu:u< i+1:=by exact_mod_cast d
  exact ⟨by omega,by exact_mod_cast l⟩

end Oda.Concrete.Smooth

