import M253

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

theorem endgame [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) (hd:d≠0):
    False:=by
  have h₁:=L.compare C A R hd
  have h₂:=L.mirror.compare C.mirror A R hd
  rw[dial_one] at h₂
  have h₃:dial Q y₀ y₁ p 1≤dial P x₀ x₁ p 0:=by rw[dial_one];linarith only [C.dx,h₂]
  obtain ⟨h,k,hh,H⟩:=C.ray
  have yy:=C.right.rev L.L.mirror.row L.L.mirror.base
  have E:=C.left.ray H P
  have D:=yy.ray (h:=-h) (k:=-k) (ρ:=ρ) (q:=q) (p:=p)
    (by intro x;rw[AddMonoidHom.neg_apply,H];ring) P
  rw[reach_neg,AddMonoidHom.neg_apply,
    reach_reverse L.L.mirror.row L.L.mirror.base (C.right.e.trans_lt C.right.f),
    L.mirror.across C.right,L.mirror.crosses C.right,sub_zero] at D
  have f:=C.toJoinStep.margin (l:=0) (k:=1) le_rfl zero_le_one zero_le_one le_rfl
  linarith only [f,D,E,mul_le_mul_of_nonneg_left h₁ hh.le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos hh C.rpos).le]

omit C in
theorem special [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) (h:ξ=false):
    b=1 ∧ c=1:=by
  rcases L.fork with hd|e
  · obtain ⟨_,_,_,_,_,_,C⟩:=L.course A R hd h
    exact False.elim (L.endgame C A R hd)
  exact e

end Road

end Oda.Concrete.Smooth

