import M96

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {C D : Set L4}

structure Shield (A C D:Set L4) (U F:Tone) (p f:L4):Prop where
  on₁:p∈A
  on₂:p+f∈A
  flat:U f=0
  high:∀x∈C,x∈A ∧ U x≤U p
  low:∀y∈D,F y<F p ∧ F y<F (p+f)

def Stays (A C:Set L4) (f:L4):=∀x∈C,Stride A x f

theorem Stays.neg (H:Stays A C (-f)):Stays A C f:=fun x hx=>by simpa using (H x hx).neg

namespace Shield
variable (H:Shield A C D U F p f)
include H

theorem flip : Shield A C D U F (p+f) (-f):=by
  refine ⟨H.on₂,by rw[add_neg_cancel_right];exact H.on₁,by rw[map_neg,H.flat,neg_zero],?_,?_⟩
  · intro x hx;rw[map_add,H.flat,add_zero];exact H.high x hx
  intro y hy;rw[add_neg_cancel_right];exact (H.low y hy).symm

theorem orient (he:F f≠0):
    ∃p' f',Shield A C D U F p' f' ∧ 0<F f' ∧ (f'=f ∨ f'= -f):=by
  rcases he.lt_or_gt with h|h
  · exact ⟨_,_,H.flip,by rw[map_neg];exact neg_pos.mpr h,.inr rfl⟩
  exact ⟨_,_,H,h,.inl rfl⟩

theorem gap (J:Shield A D C (-F) (-U) q g) (hc:C.Nonempty) : U q<U p:=by
  obtain ⟨x,hx⟩:=hc
  have hl := (J.low _ hx).1
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at hl
  exact hl.trans_le (H.high x hx).2

theorem tubes (J:Shield A D C (-F) (-U) q g) (h:BothTubes A U F p q f g):
    Stays A C f ∨ Stays A D g:=by
  rcases h with h|h
  · left;intro x hx
    have hl:=(J.low _ hx).1
    rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at hl
    exact h _ (H.high _ hx).1 hl.le (H.high _ hx).2
  right;intro y hy
  exact h _ (J.high _ hy).1 (neg_le_neg (H.low _ hy).1.le) (J.high _ hy).2

end Shield

end Oda.Concrete.Smooth

