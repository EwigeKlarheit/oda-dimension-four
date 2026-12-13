import M269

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

omit [Fintype I] in
theorem Team.critical (A:S.Team z i B N T X) (P:Pane X n t) :
    ∃ρ:ℝ,0≤ρ ∧ ((N P.c P.e:ℝ)+N P.c P.f*ρ≤0) ∧
       ((N P.reversal.c P.reversal.e:ℝ)+N P.reversal.c P.reversal.f*ρ≤0) ∧
      ((N P.c P.e:ℝ)+N P.c P.f*ρ=0 ∨
       (N P.reversal.c P.reversal.e:ℝ)+N P.reversal.c P.reversal.f*ρ=0):=by
  obtain ⟨h₁,h₂,_⟩:=A.side P
  obtain ⟨h₃,h₄,_⟩:=A.side P.reversal
  generalize N P.c P.e=j₁,N P.c P.f=j₂,N P.reversal.c P.reversal.e=j₃,
    N P.reversal.c P.reversal.f=j₄ at *
  have a:(j₁:ℝ)<0:=Int.cast_lt_zero.mpr h₁
  have b:(0:ℝ)<j₂:=Int.cast_pos.mpr h₂
  have c:(j₃:ℝ)<0:=Int.cast_lt_zero.mpr h₃
  have d:(0:ℝ)<j₄:=Int.cast_pos.mpr h₄
  let p:= -(j₁:ℝ)/j₂
  let q:= -(j₃:ℝ)/j₄
  have e:(j₁:ℝ)+j₂*p=0:=by rw[show p= -↑j₁/↑j₂ from rfl,mul_div_cancel₀ _ b.ne',add_neg_cancel]
  have f:(j₃:ℝ)+j₄*q=0:=by rw[show q= -↑j₃/↑j₄ from rfl,mul_div_cancel₀ _ d.ne',add_neg_cancel]
  rcases le_total p q with h|h
  · exact ⟨p,(div_pos (neg_pos.mpr a) b).le,e.le,by linarith only [f,mul_le_mul_of_nonneg_left h d.le],.inl e⟩
  exact ⟨q,(div_pos (neg_pos.mpr c) d).le,by linarith only [e,mul_le_mul_of_nonneg_left h b.le],f.le,.inr f⟩

end Oda.Concrete.Smooth

