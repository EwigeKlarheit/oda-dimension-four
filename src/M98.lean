import M97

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

theorem Shield.lower_gap (H:Shield A C D U F p f) (J:Shield A D C (-F) (-U) q g)
    (hd:D.Nonempty):F q<F p:=by
  obtain ⟨x,hx⟩:=hd
  have he:=(J.high x hx).2
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_le_neg_iff] at he
  exact he.trans_lt (H.low _ hx).1

theorem Stays.same (he:Stays A C g) (h:g=f ∨ g= -f) :Stays A C f:=by
  rcases h with rfl|rfl
  · exact he
  exact he.neg

theorem Board.chord (M:S.Board v i j h k) (H:Shield (S.plank i j t m) C D U F p f)
    (J:Shield (S.plank i j t m) D C (-F) (-U) q g) (hc:C.Nonempty) (hd:D.Nonempty)
    (he:0<G f) (hh:0<G g):
    Stays (S.plank i j t m) C f ∨ Stays (S.plank i j t m) D g:=by
  have hu:=H.gap J hc
  have hv:=H.lower_gap J hd
  have hj:F g=0:=by simpa using J.flat
  have hs:=M.skew_iff H.on₁ H.on₂ J.on₁ J.on₂ H.flat hj hu hv he hh
  by_cases h₁:U g=0
  · exact H.tubes J (M.parallel_tubes H.on₁ H.on₂ J.on₁ J.on₂ H.flat hj h₁ (hs.mp h₁) hu hv he hh)
  obtain ⟨p',f',H',hf,hf'⟩:=H.orient (mt hs.mpr h₁)
  obtain ⟨q',g',J',hg,hg'⟩:=J.orient (by simpa using h₁)
  have ht:=H'.tubes J' (M.skew_tubes H'.on₁ H'.on₂ J'.on₁ J'.on₂ H'.flat
    (by simpa using J'.flat) (by simpa using hg) hf (H'.gap J' hc) (H'.lower_gap J' hd))
  exact ht.imp (fun h=>h.same hf') (fun h=>h.same hg')

end Oda.Concrete.Smooth

