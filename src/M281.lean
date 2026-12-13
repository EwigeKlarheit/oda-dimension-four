import M280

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
variable (D:∀x,F x= -((n+u) x:ℝ)-r*n x)
include D

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (hx:Summit (S.RingSites z i ξ) F x)
    (hy:Summit (S.RingSites z i ξ) F y)
    (H:S.March z i ξ n t F x y)
include A R hx hy H
theorem supports :
    dial P x y (n+u) 0≤0 ∧ dial P x y (n+u) 1≤0:=by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩:=L.poles D
  have hc:F (X P.c)=F (X P.a):=by rw[Pane.f,map_sub] at h₁;linarith
  have hd:F (X Q.d)=F (X Q.b):=by rw[Q.d_eq,map_add,map_add,h₃,Pane.e,map_sub];ring
  have e:F y=F x:=le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have a₁:=A.tone_tie R P.block.ac hc (x:=x) (by rw[L.L.low.2.2.1];exact hx)
  have a₂:=A.tone_tie R Q.block.bd.symm hd.symm (x:=x) (by rw[L.L.high.2.1,Bool.not_not];exact hx)
  rw[Pane.e,map_sub] at h₂
  exact ⟨by linarith only [along D H e P 0,a₁,hc],
    by linarith only [along D H e P 1,a₂,h₂,h₄]⟩

theorem pole_drift (k:ℤ) (hk:k=0 ∨ (k=a ∧ r≤0)) :
    (k:ℝ)<drift n x y (asTone q):=by
  obtain ⟨h₁,h₂⟩:=L.supports D A R hx hy H
  have f:=L.upper_wedge A H h₂
  rcases hk with rfl|⟨hka,hr⟩
  · rw[Int.cast_zero];exact L.rising A H f.le
  subst k
  have he:(n x:ℝ)≤t:=Int.cast_le.mpr H.e
  have Hs:(n+u) x≤(n+u) (X P.a):=by
    rw[←Int.cast_le (R:=ℝ)]
    have e:F y=F x:=le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    have l:=along D H e P 0;rw[D,D,P.block.one] at l
    linarith only [l,h₁,mul_nonneg_of_nonpos_of_nonpos hr (sub_nonpos.mpr he)]
  have g:=(L.strip A hx.1 H.e).2 Hs
  have g':(q x:ℝ)-q (X P.a)≤(a:ℝ)*(n x-t):=by exact_mod_cast g
  by_contra! hn
  rw[dial_at] at f
  linarith only [f,g',mul_le_mul_of_nonneg_left hn (show 0≤(t:ℝ)+1-n x by linarith only [he])]

end Road

end Oda.Concrete.Smooth

