import M194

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

namespace JoinStep
variable (J:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
include J
omit [Fintype I]

theorem margin {l k:ℝ} (ha:0≤l) (hb:l≤1) (hc:0≤k) (hd:k≤1):
    reachAt m s y₀ y₁ F k<reachAt n t x₀ x₁ F l:=by
  exact lt_of_le_of_lt (J.right.between F hc hd).2
    ((max_lt (lt_min J.ac J.bc) (lt_min J.ad J.bd)).trans_le (J.left.between F ha hb).1)

theorem drift_cancel (hr:m= -n) :drift n x₀ x₁ F+drift m y₀ y₁ F=0:=by
  rcases J.flat with ⟨e,f⟩|e
  · simp [drift_eq,e,f]
  have a:=congrArg F e;rw[map_sub,map_sub] at a
  have b:=congrArg n e;rw[map_sub,map_sub] at b
  rw[drift_eq,drift_eq,hr,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,
    ←Int.cast_sub,b,Int.cast_sub,Int.cast_neg,Int.cast_neg,
    show -((n y₁):ℝ)- -↑(n y₀)=n y₀-(n y₁:ℝ) by ring,
    a,←add_div,sub_add_sub_cancel,sub_self,zero_div]
end JoinStep

def dial (P:Pane X n t) (x y:L4) (p:L4→+ℤ) (l:ℝ) :=
  reachAt n t x y (asTone p) l-(p (X P.a):ℝ)

theorem dial_at (P:Pane X n t) (x y:L4) (p:L4→+ℤ) (l:ℝ) :
    dial P x y p l=(p x-p (X P.a):ℝ)+(t+l-(n x:ℝ))*drift n x y (asTone p):=by
  simp only[dial,reachAt,asTone_at];ring

theorem dial_one :dial P x y p 1=dial P x y p 0+drift n x y (asTone p):=by
  rw[dial,dial,reach_one];ring

omit [Fintype I] in
theorem March.dial_summit (H:S.March z i ξ n t F x y)
    (a:L4) (ha:S.sl i a=0) (K:S.RingChange z i ξ n t F)
    (e:∀v,Summit (S.RingSites z i ξ) F v→F a<F v) (hl:0≤r) (hk:r≤1):
    F a≤reachAt n t x y F r:=by
  obtain ⟨v,hv,_⟩:=K.1
  exact (le_min (H.lo.2 a ha ⟨v,hv,e v hv⟩)
    (H.hi.2 a ha ⟨v,hv,e v hv⟩)).trans (H.between F hl hk).1

end Oda.Concrete.Smooth

