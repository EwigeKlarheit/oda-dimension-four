import M241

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

structure Course (S:Smooth V I) (z:L4) (i:I) (ξ:Bool) (n m:L4→+ℤ) (t s:ℤ) (F:Tone)
    (x₀ x₁ y₀ y₁:L4) (p q:L4→+ℤ) (ρ:ℝ) :Prop extends S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁ where
  row:m= -n
  base:s= -(t+1)
  loud:S.Loud i F
  k:S.RingChange z i ξ n t F
  l:S.RingChange z i (!ξ) m s (-F)
  rpos:0<ρ
  ray:∃h k:ℝ,0<h ∧ ∀x,F x=h*(q x-ρ*p x)+k*n x
  dx:drift n x₀ x₁ (asTone p)+drift m y₀ y₁ (asTone p)≤0
  dy:drift n x₀ x₁ (asTone q)+drift m y₀ y₁ (asTone q)≤0

namespace Course
variable (C:S.Course z i ξ n m t s F x₀ x₁ y₀ y₁ p q ρ)
include C
omit [Fintype I]
theorem mirror:S.Course z i (!ξ) m n s t (-F) y₀ y₁ x₀ x₁ q p ρ⁻¹:=by
  have h:=C.base
  refine ⟨C.toJoinStep.flip,by rw[C.row,neg_neg],by omega,C.loud.rev,C.l,
    by rw[Bool.not_not,neg_neg];exact C.k,inv_pos.mpr C.rpos,?_,
    by rw[add_comm];exact C.dy,by rw[add_comm];exact C.dx⟩
  obtain ⟨u,v,hu,e⟩:=C.ray
  refine ⟨u*ρ,v,mul_pos hu C.rpos,fun x=>?_⟩
  rw[AddMonoidHom.neg_apply,e,C.row,AddMonoidHom.neg_apply,Int.cast_neg]
  have :=C.rpos.ne'
  field_simp;ring

theorem reflect (g h:L4) :S.Course z i (!ξ) n m t s (-F) y₁ y₀ x₁ x₀
    (twirl m g p) (twirl n h q) ρ:=by
  have e:n= -m:=by rw[C.row,neg_neg]
  have u:=C.base
  refine ⟨C.toJoinStep.reversal C.row C.base,C.row,C.base,C.loud.rev,C.l.back e (by omega),
    by rw[Bool.not_not,neg_neg];exact C.k.back C.row C.base,C.rpos,?_,?_,?_⟩
  · obtain ⟨u,v,hu,k⟩:=C.ray
    refine ⟨u,-v-u*(q h+ρ*p g),hu,fun x=>?_⟩
    rw[AddMonoidHom.neg_apply,k,twirl_at,twirl_at,C.row,AddMonoidHom.neg_apply];push_cast;ring
  · rw[drift_reverse e,drift_reverse C.row x₀ x₁,drift_row p (C.right.e.trans_lt C.right.f),
      C.left.reverse_drift C.row];linarith only [C.dx]
  rw[drift_reverse e,drift_reverse C.row x₀ x₁,drift_row q (C.left.e.trans_lt C.left.f),
      C.right.reverse_drift e];linarith only [C.dy]
end Course

end Oda.Concrete.Smooth

