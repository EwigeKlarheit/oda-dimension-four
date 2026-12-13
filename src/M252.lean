import M251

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
include A R

theorem breakaway (hd:d≠0) (h:(upper a b:ℝ)<dial P x₀ x₁ p 0):
    False:=by
  obtain ⟨ha,hc,hv,he⟩:=L.mirror.narrow C.mirror A R hd h
  obtain ⟨hb,hr,hq⟩:=L.large C A R h
  have hp:(b:ℝ)<dial P x₀ x₁ p 0:=lt_of_le_of_lt (by
    exact_mod_cast (show b≤upper a b by unfold upper;rw[if_pos hb.le];omega)) h
  have k:=L.low_bound C A R
  rw[ha,Int.cast_one] at k
  have hρ:1<2*ρ:=by linarith only [hv,k,mul_lt_mul_of_pos_left hp C.rpos]
  have hb':b=1:=by
    by_contra! hn
    have h:(2:ℝ)≤b:=by exact_mod_cast (show 2≤b by omega)
    linarith only [hρ,hr,mul_le_mul_of_nonneg_left h C.rpos.le]
  have hc':c= -1:=by rcases hc with e|e <;> have :=L.det <;> rw[ha,hb',e] at this <;>omega
  rw[ha,hc',show upper 1 (-1)=0 by decide,Int.cast_zero] at he
  rw[hb',Int.cast_one] at k hr
  refine L.slip C A ha hb' hc' hq hv (by linarith only [he,C.dy]) ?_
  apply le_of_mul_le_mul_left _ C.rpos
  linarith only [k,mul_nonneg (sub_nonneg.mpr hr) (show 0≤1-dial P x₀ x₁ q 0 by linarith only [hv])]

end Road

end Oda.Concrete.Smooth

