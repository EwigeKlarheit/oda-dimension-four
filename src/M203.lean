import M202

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

theorem stake_lower {a b u w c d i:ℤ}
    (ha:0<a) (hb:0<b) (hd:0<d) (hc:b*d<c)
    (hi:0≤ i) (hu:u≤ i) (hw: -i<w) (pressure:d*w<c*(u-a*i)):
    a=1 ∧ 2≤ i ∧ w<0 ∧ w-b*u≤ -b*i-1:=by
  have ht:u-a*i≤0:=by nlinarith
  have lt:w<b*(u-a*i):=by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [pressure,mul_le_mul_of_nonpos_right hc.le ht]
  have hn:w<0:=lt.trans_le (mul_nonpos_of_nonneg_of_nonpos hb.le ht)
  have e:a=1:=by
    by_contra he
    have h:u-a*i≤ -i:=by nlinarith [show 2≤a by omega]
    have e:=mul_le_mul_of_nonpos_right (show 1≤b by omega) ht
    linarith
  rw[e,one_mul] at lt
  exact ⟨e,by omega,hn,by linarith⟩

theorem stake_mean {b i k:ℤ} {x h u w y v:ℝ}
    (hb:0<b) (hi:2≤ i) (hk:2≤k) (hx:x<1) (hh:0<h)
    (e:w=h-i*u) (f:v=h+k*u)
    (l:w-b*(x-i*y)≤ -(b:ℝ)*i-1)
    (r:v-b*(x+k*y)≤k-1):False:=by
  have hi':(2:ℝ)≤ i:=by exact_mod_cast hi
  have hk':(2:ℝ)≤k:=by exact_mod_cast hk
  have e₁:(0:ℝ)≤(i:ℝ)*(k:ℝ)-i-k:=by nlinarith
  have hb':(1:ℝ)≤b:=by exact_mod_cast hb
  have f₁: -(b:ℝ)<h-b*x:=by nlinarith
  have f₂:(0:ℝ)<(i:ℝ)+k:=by linarith
  rw[e] at l;rw[f] at r
  linarith only [mul_nonneg (sub_nonneg.mpr hb') e₁,mul_lt_mul_of_pos_left f₁ f₂,
    mul_le_mul_of_nonneg_left l (show (0:ℝ)≤k by linarith),
    mul_le_mul_of_nonneg_left r (show (0:ℝ)≤ i by linarith)]

end Oda.Concrete.Smooth

