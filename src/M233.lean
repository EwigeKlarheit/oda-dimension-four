import M232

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

omit [Fintype I] in
theorem Fence.twin {Y F F':ℤ} (h₁:Fence N P (k+1) (Y+k) F)
    (h₂:Fence N P (k+1) Y F') (A:S.Team z i B N T X) (hk:0≤k)
    (he:F'=F-k*d) (hd:d≤ -2 ∨ 2≤d): 2*Y≤k+1:=by
  by_cases hy:Y≤0
  · omega
  obtain ⟨hf,hg⟩:=h₁.middle A (by omega)
  obtain ⟨h₃,h₄,h₅,h₆⟩:=A.side P
  by_contra! H
  rcases hd with e|e
  · have :=mul_le_mul_of_nonneg_left e hk
    have h:=mul_nonneg h₅.le (show 0≤F+F'-2*(k+1) by omega)
    linarith only [h₁.right,h₂.right,h,mul_nonneg h₆.le (show 0≤2*Y-k-2 by omega)]
  have :=mul_le_mul_of_nonneg_left e hk
  have h:=mul_nonneg_of_nonpos_of_nonpos h₃.le (show F+F'≤0 by omega)
  linarith only [h₁.left,h₂.left,h,mul_nonneg h₄.le (show 0≤2*Y-k-2 by omega)]

omit [Fintype I] in
theorem Window.half {Y F:ℤ} (H:Window N P a b c d k Y F)
    (A:S.Team z i B N T X) (ha:0<a) (hb:b≠0) (hd:d≠0) (det:b*c-a*d=1)
    (he:upper a c=lower a c):2*(Y+k*upper a c)≤k+1:=by
  have hk:=H.k0
  obtain ⟨rfl,rfl|rfl⟩:=narrow_height ha det he
  · have h:=H.f₃
    rw[show Y+k*(1+1)=Y+k+k by ring] at h
    rw[show upper 1 1=1 by decide,mul_one]
    by_cases hw:b≤ -2 ∨ 2≤b
    · have g:=H.f₂;rw[mul_one] at g
      exact h.twin g A hk (d:=-b) (by ring) (by omega)
    have g:=H.f₁;rw[mul_one] at g
    exact h.twin g A hk (d:=-d) (by ring) (by omega)
  have h:=H.f₁;rw[mul_one] at h
  rw[show upper 1 (-1)=0 by decide,mul_zero,add_zero]
  by_cases hw:b≤ -2 ∨ 2≤b
  · exact h.twin H.f₀ A hk (d:=-b) (by ring) (by omega)
  have g:=H.f₃;rw[add_neg_cancel,mul_zero,add_zero] at g
  exact h.twin g A hk (d:=d) (by ring) (by omega)

end Oda.Concrete.Smooth

