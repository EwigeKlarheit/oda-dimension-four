import M201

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

theorem base_limit (H:S.March z i ξ n t F x y):
    (-p P.f:ℝ)*dial P x y w 0 < p Q.e*dial P x y u 0:=by
  have hh:reachAt n t x y (asTone p) 0<p (X P.a):=
    (H.between (asTone p) le_rfl zero_le_one).2.trans_lt
      (max_lt (Int.cast_lt.mpr (L.hp.site _ H.lo.1)) (Int.cast_lt.mpr (L.hp.site _ H.hi.1)))
  have e:=L.dial_formula A R H p 0
  rw [show dial P x y p 0=reachAt n t x y (asTone p) 0-p (X P.a) from rfl] at e
  linarith only [e,mul_lt_mul_of_pos_left hh (Int.cast_pos.mpr L.ha : (0:ℝ)<a)]

theorem base_pos (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F) (H:S.March z i ξ n t F x y):
    0<dial P x y u 0 ∧ 0<dial P x y w 0:=by
  have h:=L.lower_tilt A R J K M hf H
  have h' := L.base_limit A R H
  obtain ⟨e,f,g⟩:=L.steepF J
  have ep:(0:ℝ)< -(p P.f:ℝ):=by exact_mod_cast L.steep.2.1
  have h₁:0<dial P x y u 0:=by
    by_contra! hn
    linarith only [mul_le_mul_of_nonpos_right g.le hn,
      mul_le_mul_of_nonneg_left h ep.le,mul_lt_mul_of_pos_left h' (neg_pos.mpr f)]
  exact ⟨h₁,pos_of_mul_pos_right ((mul_pos e h₁).trans_le h) (neg_pos.mpr f).le⟩
end Lane

end Oda.Concrete.Smooth

