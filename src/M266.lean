import M265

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
    (hρ:0≤ρ) (K:S.RingChange z i ξ n t F) (H:S.March z i ξ n t F x y)
include A R hρ K H

theorem plunge (e:drift n x y (asTone q)<a) :
    (n+u) (X P.a)<(n+u) x ∧ drift n x y (asTone (n+u))<0:=by
  have g:=L.inclined A H (L.high_side D A R hρ K H) e
  exact ⟨g,tilting H (L.low_side D A R hρ K H) g⟩

theorem ascend (e:drift n x y (asTone q)<a) (f:F x=F y) :0<r:=by
  have g:=L.rising A H (L.high_side D A R hρ K H)
  have v:=D.drift_ray H
  rw[show drift n x y F=0 by rw[drift_eq,f,sub_self,zero_div]] at v
  linarith only [v,g,mul_nonpos_of_nonneg_of_nonpos hρ (L.plunge D A R hρ K H e).2.le]

theorem fixed (e:r<a):
    ((N P.c P.e:ℝ)+N P.c P.f*ρ)*(((n+u) x:ℝ)-(n+u) (X P.a))<0:=by
  obtain ⟨v,hv,_⟩:=K.1
  have u₁:F (X P.c)=F (X P.a)+1:=by
    have h:=(L.horizontal D).2.1
    rw[Pane.f,map_sub] at h;linarith
  have u₂:=H.lo.2 (X P.c) (A.hit P.c).fit.1 ⟨v,hv,by linarith only [u₁,(L.supremum D A R hρ hv).2.2 e]⟩
  exact L.wedge_real A H.lo.1 H.e e.le (by rw[←D.delta];linarith only [u₁,u₂])

theorem persist (e:drift n x y (asTone q)<a) (f:r<a)
    (H':S.March z i ξ n t F x₀ x₁) :drift n x₀ x₁ (asTone (n+u))<0:=by
  have b:0<(((n+u) x:ℝ)-(n+u) (X P.a)):=sub_pos.mpr
    (Int.cast_lt.mpr (L.plunge D A R hρ K H e).1)
  have h:=neg_of_mul_neg_left (L.fixed D A R hρ K H f) b.le
  apply tilting H' (L.low_side D A R hρ K H')
  rw[←Int.cast_lt (R:=ℝ)]
  by_contra! hn
  exact (L.fixed D A R hρ K H' f).not_ge
    (mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr hn))

end Road

end Oda.Concrete.Smooth

