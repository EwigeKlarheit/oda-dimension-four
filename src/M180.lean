import M179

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
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

theorem sharp_lower (hx:S.Zone z i (!ξ) (embed x)) (he:n x≤t):
    u x-u (X P.a)≤t-n x ∧
    (0<u x-u (X P.a)→b*(u x-u (X P.a))≤w x-w (X P.a)):=by
  let j:=t-n x
  have hj:0≤j:=sub_nonneg.mpr he
  obtain ⟨v,ev,hv⟩:=L.at_site A R hx
  by_cases hp:0<u x-u (X P.a)
  · have big:j+1≤u x-u (X P.a)+j*c:=by nlinarith [L.hc]
    have hh:v+j*d<j+1:=by
      refine (L.board.sharp A big ?_).2
      intro h hh
      have h₀:=(A.spear hh).site _ hx
      have h₁:=(A.hit Q.c).le h
      rw[←(A.hit h).eq] at h₁
      have h₂:=L.link.col₂ (N h)
      rw[Pane.f,map_sub] at h₂
      have h₃:=hv (N h)
      rw[show n x-t= -j by dsimp[j];omega] at h₃
      linarith only [h₀,h₃,mul_le_mul_of_nonneg_left h₁ hj,congrArg (j*·) h₂]
    have hv₀:v≤0:=by nlinarith [L.hd]
    refine ⟨?_,fun _=>by linarith only [ev,mul_nonpos_of_nonneg_of_nonpos L.ha.le hv₀]⟩
    by_contra! hn
    have large:j+1≤u x-u (X P.a):=by unfold j;omega
    refine (not_lt.mpr hv₀) (L.board.sharp A large ?_).1
    intro h hh
    have h₀:=(A.spear hh).site _ hx
    have h₁:=(A.hit Q.a).le h
    rw[←(A.hit h).eq] at h₁
    have h₂:=hv (N h)
    rw[show n x-t= -j by dsimp[j];omega] at h₂
    linarith only [h₀,h₂,mul_le_mul_of_nonneg_left h₁ hj]
  exact ⟨by omega,fun h=>False.elim (hp h)⟩
end Lane

end Oda.Concrete.Smooth

