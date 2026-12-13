import M259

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
variable (D:Focus n u q ρ r F)
include D

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem supremum (h:0≤ρ) (hx:Summit (S.RingSites z i ξ) F x):
    1-ρ<F x-F (X P.a) ∧ (a:ℝ)-r<F x-F (X P.a) ∧ (r<a→1<F x-F (X P.a)):=by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=L.horizontal D
  have hc:F (X P.c)=F (X P.a)+1:=by rw[Pane.f,map_sub] at h₂;linarith
  have hd:F (X P.d)=F (X P.a)+1-ρ:=by rw[P.d_eq,map_add,map_add,h₁,h₂];ring
  have hb:F (X Q.b)=F (X P.a)+a-r:=by rw[Pane.e,map_sub] at h₃;linarith
  have hq:F (X Q.d)=F (X Q.b)+1:=by rw[Q.d_eq,map_add,map_add,h₄,Pane.e,map_sub];ring
  have f:=A.tone_pair R P.block.cd (L.L.low.2.2.1.trans L.L.low.2.2.2.symm)
    (L.audible D) (by linarith) (x:=x) (by rw[L.L.low.2.2.2];exact hx)
  have g:=A.tone_reach R (a:=Q.b) (b:=Q.d) (F:=F) (by linarith)
    (x:=x) (by rw[L.L.high.2.1,Bool.not_not];exact hx)
  refine ⟨by linarith,by linarith,fun hr=>?_⟩
  have :=A.tone_reach R (a:=P.c) (b:=Q.d) (F:=F) (by linarith)
    (x:=x) (by rw[L.L.low.2.2.1];exact hx)
  linarith

theorem pinned (h:0≤ρ) (e:r<a) (hx:Summit (S.RingSites z i ξ) F x) (he:n x≤t):
    ((N P.c P.e:ℝ)+N P.c P.f*ρ)*(((n+u) x:ℝ)-(n+u) (X P.a))<0:=
  L.wedge_real A hx.1 he e.le (by rw[←D.delta];exact ((L.supremum D A R h hx).2.2 e).le)

end Road

end Oda.Concrete.Smooth

