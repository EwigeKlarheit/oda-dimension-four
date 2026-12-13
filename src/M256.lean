import M255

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

omit [Fintype I]

theorem strip (A:S.Team z i B N T X) (hx:S.Zone z i ξ (embed x)) (he:n x≤t):
    q x≤q (X P.a) ∧
    ((n+u) x≤(n+u) (X P.a) → q x-q (X P.a)≤a*(n x-t)):=by
  have K:=L.window A hx (sub_nonneg.mpr he) (by omega)
  rw[AddMonoidHom.add_apply,AddMonoidHom.add_apply,P.block.one]
  constructor
  · by_contra! hn
    have e:=K.f₂.middle A (by omega)
    by_cases hf:u x-u (X P.a)≤t-n x
    · have e':=K.f₃.middle A (by nlinarith only [hn,mul_nonneg (sub_nonneg.mpr he) L.pos.le])
      omega
    omega
  intro h
  by_contra! hn
  have e:=K.f₃.middle A (by linarith only [hn])
  omega

theorem reverse_s (x:L4) :
    (n+twirl n (X Q.d-X P.d) u) x-
      (n+twirl n (X Q.d-X P.d) u) (X P.reversal.a)
    =1-((n+u) x-(n+u) (X P.a)):=by
  have e:u (X Q.d-X P.d)= -2:=by
    have h:=L.bot.ug
    rw[map_sub] at h
    rw[map_sub,Q.d_eq,P.d_eq,map_add,map_add,map_add,map_add,L.ue,L.uf,L.bot.ue,L.bot.uf]
    omega
  simp only[AddMonoidHom.add_apply,twirl_at,e,P.rev_a,map_add,L.bot.ne,L.bot.nf,L.bot.ue,L.bot.uf]
  ring

theorem opstrip (A:S.Team z i B N T X) (hx:S.Zone z i (!ξ) (embed x)) (he:n x≤t):
    1+a*(n x-t)≤q x-q (X P.a) ∧
    ((n+u) (X P.a)<(n+u) x → q (X P.a)<q x):=by
  obtain ⟨h,k⟩:=L.reflect.strip A hx he
  have e:=L.reverse_y x
  have f:=L.reverse_s x
  rw [add_sub_cancel_right] at e
  constructor
  · omega
  intro hq
  have :=k (by omega)
  omega

end Road

end Oda.Concrete.Smooth

