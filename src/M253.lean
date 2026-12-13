import M252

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
theorem cap (hd:d≠0): 2*dial P x₀ x₁ q 0≤1:=by
  by_contra! h
  have h₁:(lipFlag a c:ℝ)≤1:=by exact_mod_cast (lip_bounds a c).2
  exact L.mirror.breakaway C.mirror A R hd (L.vault C A hd (h₁.trans_lt h))

theorem compare (hd:d≠0):dial P x₀ x₁ q 0≤dial Q y₀ y₁ q 1:=by
  have h₁:=L.cap C A R hd
  have h₂:=L.reflect.cap (C.reflect _ _) A R hd
  rw[L.reverse_dial (C.right.rev L.L.mirror.row L.L.mirror.base)] at h₂
  have h₃:=L.mirror.crosses C.right 0
  rw[sub_zero] at h₃
  linarith only [h₁,h₂,h₃]

end Road

end Oda.Concrete.Smooth

