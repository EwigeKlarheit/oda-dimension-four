import M268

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

theorem barrier [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (hρ:0≤ρ) (K:S.RingChange z i ξ n t F)
    (e:(N P.c P.e:ℝ)+N P.c P.f*ρ≤0):
    0<r ∧ ((N P.c P.e:ℝ)+N P.c P.f*ρ=0→(a:ℝ)≤r):=by
  have ha:(0:ℝ)<a:=Int.cast_pos.mpr L.pos
  rcases lt_or_ge r (a:ℝ) with hr|hr
  · obtain ⟨x,hx,he⟩:=K.2
    rw[asTone_at,Int.cast_le] at he
    have hp:=L.pinned D A R hρ hr hx he
    have hu:0<((n+u) x:ℝ)-(n+u) (X P.a):=by
      by_contra! hn;exact hp.not_ge (mul_nonneg_of_nonpos_of_nonpos e hn)
    have hq:=(L.strip A hx.1 he).1
    have h:= (L.supremum D A R hρ hx).2.2 hr
    rw[D.delta] at h
    constructor
    · by_contra! hn
      linarith only [h,(Int.cast_le.mpr hq:(q x:ℝ)≤q (X P.a)),mul_nonneg hρ hu.le,
        mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (Int.cast_le.mpr he:(n x:ℝ)≤t))]
    intro g;rw[g,zero_mul] at hp;exact hp.false.elim
  exact ⟨ha.trans_le hr,fun _=>hr⟩

end Road

end Oda.Concrete.Smooth

