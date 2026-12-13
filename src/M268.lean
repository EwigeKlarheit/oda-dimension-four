import M267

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

theorem half_line [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (hρ:0≤ρ) (K:S.RingChange z i ξ n t F) (M:S.RingChange z i (!ξ) n t (-F)):False:=by
  obtain ⟨x,y,v,j,C,h⟩:=K.couplet R M (L.audible D) (-asTone q)
  rw[drift_neg,drift_neg,neg_le_neg_iff] at h
  have E:=L.refocus D
  have g:=L.rising A C.c₁ (L.high_side D A R hρ K C.c₁)
  have g':=L.reflect.rising A C.c₂ (L.reflect.high_side E A R hρ M C.c₂)
  have h₁:drift n x y (asTone q)<a:=by rw[L.drift_y C.c₂] at g';linarith
  have h₂:drift n v j (asTone (twirl n (X Q.d-X P.d) q))<a:=by rw[L.drift_y C.c₂];linarith
  have l:=(L.plunge D A R hρ K C.c₁ h₁).2
  have l':=(L.reflect.plunge E A R hρ M C.c₂ h₂).2
  rw[L.drift_s] at l'
  rcases C.flat with ⟨e,f⟩|e
  · have r₀:=L.ascend D A R hρ K C.c₁ h₁ e
    have r₁:=L.reflect.ascend E A R hρ M C.c₂ h₂ (by rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,f])
    obtain ⟨x₀,x₁,y₀,y₁,C',v'⟩:=K.couplet R M (L.audible D) (asTone (n+u))
    have e₁:=L.persist D A R hρ K C.c₁ h₁ (by linarith) C'.c₁
    have e₂:=L.reflect.persist E A R hρ M C.c₂ h₂ (by linarith) C'.c₂
    rw[L.drift_s] at e₂;linarith
  have w:drift n x y (asTone (n+u))=drift n v j (asTone (n+u)):=
    grade_same (a:=(x,y)) (b:=(v,j)) e _ _
  linarith

end Road

end Oda.Concrete.Smooth

