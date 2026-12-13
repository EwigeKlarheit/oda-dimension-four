import M204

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
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem stake (H:S.March z i ξ n t F x y)
    (hh:0<dial P x y w 0) (hy: -1<drift n x y (asTone u))
    (hf:drift n x y (asTone w)<1):1≤dial P x y u 0:=by
  by_contra! hx
  have hn:=sub_nonneg.mpr H.e
  obtain ⟨e,f⟩:=int_anchored hn hx hh hy hf (dial_low P x y u) (dial_low P x y w)
  have pressure:=L.pressure A R H.lo.1 H.e
  rw [←neg_sub t,mul_neg,←sub_eq_add_neg] at pressure
  obtain ⟨ha,hi,hw,hl⟩:=stake_lower L.ha L.hb L.steep.2.1 L.steep.1 hn e f pressure
  have hu:0<drift n x y (asTone w):=by
    by_contra! h
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (Int.cast_nonneg hn) h,
      dial_low P x y w,show ((w x-w (X P.a):ℤ):ℝ)<0 by exact_mod_cast hw]
  have hp:0<w y-w (X P.a):=by
    have hm:=add_pos_of_pos_of_nonneg hh (mul_nonneg
      (Int.cast_nonneg (sub_nonneg.mpr H.f.le)) hu.le)
    rwa [←H.dial_high P w, Int.cast_pos] at hm
  have hk:=L.sharp_upper A R H.hi.1 H.f
  have ht:=L.narrow_upper A R H.hi.1 H.f ha hp
  apply stake_mean L.hb hi (show 2≤n y-t by omega) hx hh
    (dial_low P x y w) (H.dial_high P w) (y:=drift n x y (asTone u))
  · rw[←dial_low P x y u];exact_mod_cast hl
  rw[←H.dial_high P u];exact_mod_cast ht

theorem slope_bound (H:S.March z i ξ n t F x y) (hh:0<dial P x y w 0):
    drift n x y (asTone w)<1:=by
  have hk:=L.sharp_upper A R H.hi.1 H.f
  have hc:((w y-w (X P.a):ℤ):ℝ) < ((n y-t:ℤ):ℝ):=by
    exact_mod_cast (by omega : w y-w (X P.a)<n y-t)
  rw[H.dial_high] at hc
  by_contra! h
  linarith only [hc,hh,mul_le_mul_of_nonneg_left h
    (Int.cast_nonneg (sub_nonneg.mpr H.f.le))]
end Lane

end Oda.Concrete.Smooth

