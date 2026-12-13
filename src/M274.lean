import M273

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

theorem positive_half [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (h:0<k') (g:0≤ρ) (w₁:∀x,F x=k'*q x-ρ*(n+u) x-r*n x)
    (K:S.RingChange z i ξ n t F) (M:S.RingChange z i (!ξ) n t (-F)):False:=by
  let G:=k'⁻¹ • F
  have E:Focus n u q (ρ/k') (r/k') G:=by
    intro x
    unfold G
    rw[AddMonoidHom.smul_apply,smul_eq_mul,w₁]
    have :=h.ne';field_simp
  exact L.half_line E A R (div_nonneg g h.le)
    (K.enlarge (inv_pos.mpr h) (fun _=>rfl))
    (M.enlarge (inv_pos.mpr h) (by intro x;unfold G;rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,
                                     AddMonoidHom.smul_apply,smul_eq_mul,mul_neg]))

theorem negative_half [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (h:k'<0) (g:0≤ρ+k'*a) (w₁:∀x,F x=k'*q x-ρ*(n+u) x-r*n x)
    (K:S.RingChange z i ξ n t F) (M:S.RingChange z i (!ξ) n t (-F)):False:=by
  apply L.align.mirror.positive_half A R (r:=r-k'*a) (neg_pos.mpr h) g _
    (M.back L.L.row L.L.base)
    (by rw[Bool.not_not,neg_neg];exact K.back L.L.row L.L.base)
  intro x
  rw[AddMonoidHom.neg_apply,w₁,L.L.row]
  simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,AddMonoidHom.neg_apply,zsmul_eq_mul,Int.cast_id]
  push_cast;ring

end Road

end Oda.Concrete.Smooth

