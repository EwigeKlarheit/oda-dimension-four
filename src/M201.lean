import M200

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

omit [Fintype I] A R [Fintype α] in
theorem vertical (J:Glint p q n F): -F P.f=c*F Q.e+a*F Q.f:=by
  obtain ⟨e,f,l,_,_,Z⟩:=J
  rw[Z,Z,Z,(left_end P).2,L.board.horiz.1,L.board.horiz.2,
    L.link.inverse₂,L.link.inverse₂ q,Int.cast_zero]
  push_cast;ring

theorem strict_top (H:S.March z i ξ n t F x y) (f:L4→+ℤ)
    (site:∀x,S.Zone z i ξ (embed x)→f x<f (X Q.d)):
    (f Q.e:ℝ)*(c*dial P x y w 1-dial P x y u 1-a) +
      a*f Q.f*(dial P x y w 1-1)<0:=by
  have hh:reachAt n t x y (asTone f) 1<f (X Q.d):=
    (H.between (asTone f) zero_le_one le_rfl).2.trans_lt
      (max_lt (Int.cast_lt.mpr (site _ H.lo.1)) (Int.cast_lt.mpr (site _ H.hi.1)))
  rw[Q.d_eq,map_add,map_add,Int.cast_add,Int.cast_add] at hh
  have e:=L.dial_formula A R H f 1
  rw[L.link.inverse₂,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_neg] at e
  unfold dial at e ⊢
  linarith only [e,mul_lt_mul_of_pos_left hh (Int.cast_pos.mpr L.ha : (0:ℝ)<a)]

theorem peak (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (hf:S.Loud i F) (H:S.March z i ξ n t F x y) (h:F Q.f≤0): dial P x y w 1<1:=by
  by_contra! hn
  have hd:B Q.d=ξ:=by simpa using L.board.high.2.2.2
  obtain ⟨e,f⟩:=(A.spear hd).test_d
  have hy:=L.strict_top A R H _ (A.spear hd).site
  have hh:(c:ℝ)*dial P x y w 1-dial P x y u 1-a<0:=by
    by_contra! hk
    exact hy.not_ge (add_nonneg (mul_nonneg (Int.cast_pos.mpr e).le hk) (mul_nonneg
      (mul_nonneg (Int.cast_nonneg L.ha.le) (Int.cast_nonneg f.le)) (sub_nonneg.mpr hn)))
  have hv:=L.vertical J
  linarith only [mul_neg_of_pos_of_neg (L.steepF J).1 hh,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Int.cast_nonneg L.ha.le) h) (sub_nonneg.mpr hn),L.upper_cross A R J K hf H h,
    congrArg (·*dial P x y w 1) hv]
end Lane

end Oda.Concrete.Smooth

