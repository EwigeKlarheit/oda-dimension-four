import M246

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

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A

omit [Fintype I] [Fintype α] in
theorem identity (l:ℝ):
    dial P x₀ x₁ p l=(a:ℝ)*dial P x₀ x₁ u l+(b:ℝ)*dial P x₀ x₁ q l:=by
  rw[C.left.frame A L.bot,L.xe,L.xf,map_sub,L.toLines.path.1,sub_self,Int.cast_zero,zero_mul,
    add_zero]

include R
theorem large (h:(upper a b:ℝ)<dial P x₀ x₁ p 0):
    0<b ∧ ρ*b≤1 ∧ 0<dial P x₀ x₁ q 0:=by
  have h₁:=L.low_bound C A R
  have E:=L.identity C A 0
  have ha:0<(a:ℝ):=Int.cast_pos.mpr L.pos
  have ee:=C.left.hinge A L.bot L.L.low.2.2.1 L.L.low.2.2.2
  have hb:0<b:=by
    by_contra! hb
    have h₂: (a:ℝ)+b < dial P x₀ x₁ p 0:=by
      apply lt_of_le_of_lt _ h
      exact_mod_cast (show a+b≤upper a b by unfold upper;split <;>omega)
    have e:1≤dial P x₀ x₁ q 0:=by linarith only [h₁,mul_lt_mul_of_pos_left h₂ C.rpos]
    linarith only [h₂,E,mul_lt_mul_of_pos_left (ee e).2 ha,
      mul_le_mul_of_nonpos_left e (Int.cast_nonpos.mpr hb : (b:ℝ)≤0)]
  have h₂: (b:ℝ)<dial P x₀ x₁ p 0:=by
    apply lt_of_le_of_lt _ h
    exact_mod_cast (show b≤upper a b by unfold upper;rw[if_pos hb.le];omega)
  have h₃: (a:ℝ)<dial P x₀ x₁ p 0:=by
    apply lt_of_le_of_lt _ h
    exact_mod_cast (show a≤upper a b by unfold upper;rw[if_pos hb.le];omega)
  have hu:ρ*b≤1:=by
    by_contra! hh
    have f:=L.near_bound C A R hh
    have e:1≤dial P x₀ x₁ q 0:=by linarith only [f,mul_lt_mul_of_pos_left h₂ C.rpos]
    have u: (b:ℝ)*dial P x₀ x₁ q 0<dial P x₀ x₁ p 0:=
      by linarith only [E,mul_pos ha (ee e).1]
    linarith only [f,mul_lt_mul_of_pos_left u C.rpos,
      mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr e)]
  refine ⟨hb,hu,?_⟩
  linarith only [h₁,mul_lt_mul_of_pos_left h₃ C.rpos,hu]

end Road

end Oda.Concrete.Smooth

