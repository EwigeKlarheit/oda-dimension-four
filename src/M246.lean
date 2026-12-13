import M245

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

theorem low_bound :
    1-ρ*((a:ℝ)+b)≤dial P x₀ x₁ q 0-ρ*dial P x₀ x₁ p 0:=by
  have e:F (X P.d)≤F (X P.c):=by
    have h:F P.e≤0:=by
      obtain ⟨j,k,hj,E⟩:=C.ray
      rw[E,L.bot.we,L.xe,L.bot.ne,Int.cast_zero,mul_zero,add_zero,zero_sub,mul_neg]
      exact neg_nonpos.mpr (mul_pos hj (mul_pos C.rpos (Int.cast_pos.mpr L.pos))).le
    rw[P.d_eq,map_add,map_add,Pane.f,map_sub];linarith
  have f:=C.left.dial_summit (X P.d) (A.hit P.d).fit.1 C.k
    (fun _ h=>A.tone_pair R P.block.cd (L.L.low.2.2.1.trans L.L.low.2.2.2.symm)
      C.loud e (by rw[L.L.low.2.2.2];exact h)) (r:=0) le_rfl zero_le_one
  obtain ⟨h,k,hh,H⟩:=C.ray
  have v:=C.left.ray H P
  rw[P.d_eq,map_add,map_add,H P.e,H P.f,L.bot.we,L.bot.wf,L.bot.ne,L.bot.nf,L.xe,L.xf,
    Int.cast_zero,Int.cast_one] at f
  apply le_of_mul_le_mul_left _ hh
  linarith only [f,v]

theorem near_bound (h:1<ρ*b):
    1-ρ*b≤dial P x₀ x₁ q 0-ρ*dial P x₀ x₁ p 0:=by
  obtain ⟨j,k,hj,H⟩:=C.ray
  have e:F (X P.c)<F (X P.a):=by
    have g:F P.f<0:=by
      rw[H,L.bot.wf,L.xf,L.bot.nf,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
      exact mul_neg_of_pos_of_neg hj (sub_neg.mpr h)
    rw[Pane.f,map_sub] at g;exact sub_neg.mp g
  have f:=C.left.dial_summit (X P.c) (A.hit P.c).fit.1 C.k
    (fun _ h=>A.tone_reach R e (by rw[L.L.low.2.2.1];exact h)) (r:=0) le_rfl zero_le_one
  have v:=C.left.ray H P
  rw[show X P.c=X P.a+P.f by rw[Pane.f];abel,map_add,H P.f,L.bot.wf,L.bot.nf,L.xf,
    Int.cast_zero,Int.cast_one] at f
  apply le_of_mul_le_mul_left _ hj
  linarith only [f,v]

end Road

end Oda.Concrete.Smooth

