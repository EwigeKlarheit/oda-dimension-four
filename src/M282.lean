import M281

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

theorem pole_order [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (k:ℤ) (hk:k=0 ∨ (k=a ∧ r≤0)):
    Orders (crown (S.RingSites z i ξ) F) (asTone n) t (asTone (q-k • n)):=by
  intro y hy x hx
  have H:=summit_march hx.1 hy.1 (Int.cast_le.mp hx.2) (Int.cast_lt.mp hy.2)
  have g:=L.pole_drift D A R hx.1 hy.1 H k hk
  rw[drift_eq,asTone_at,asTone_at] at g
  have e:=(lt_div_iff₀ H.wid).mp g
  simp only [asTone_at,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
  push_cast;linarith only [e]

theorem polar_end [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (K:S.RingChange z i ξ n t F) (M:S.RingChange z i (!ξ) n t (-F)):False:=by
  obtain ⟨k,hk,hr⟩:∃k:ℤ,(k=0 ∨ (k=a∧r≤0)) ∧ (a-k=0 ∨ (a-k=a∧-r≤0)):=by
    rcases le_total 0 r with g|g
    · exact ⟨0,.inl rfl,.inr ⟨sub_zero _,neg_nonpos.mpr g⟩⟩
    exact ⟨a,.inr ⟨rfl,g⟩,.inl (sub_self _)⟩
  have e:=L.reflect.pole_order (L.repole D) A R (a-k) hr
  have E:asTone (twirl n (X Q.d-X P.d) q-(a-k) • n)= -asTone (q-k • n):=by
    apply AddMonoidHom.ext;intro y
    simp only [AddMonoidHom.neg_apply,asTone_at,AddMonoidHom.sub_apply,twirl_at,L.tilt,
      AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    push_cast;ring
  rw[E] at e
  obtain ⟨v,g,_,_⟩:=L.poles D
  exact RingChange.unit_block R ⟨P.e,L.bot.re,by rw[v];norm_num⟩ K M
    (L.pole_order D A R k hk) e L.bot.rf g L.bot.nf (by simp[L.bot.nf,L.bot.wf])

omit D in
theorem cell [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i):False:=by
  obtain ⟨F,r,D,K,M⟩:=L.pole A R
  exact L.polar_end D A R K M

end Road

end Oda.Concrete.Smooth

