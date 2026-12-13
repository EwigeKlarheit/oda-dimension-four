import M277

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

theorem RingChange.unit_aux (R:S.Outside z i) (hf:S.Loud i F)
    (H:S.RingChange z i false n t F) (K:S.RingChange z i true n t (-F))
    (O:Orders (crown (S.RingSites z i false) F) (asTone n) t (asTone q))
    (E:Orders (crown (S.RingSites z i true) (-F)) (asTone n) t (-asTone q))
    (hi:S.row i x=0) (hf':F x=0) (he:n x=0) (hu:q x=1):False:=by
  have D:S.RingSites z i false=S.deck i 0:=by ext x;exact Zone.bot_equiv
  change Turns (S.RingSites z i false) (asTone n) (t:ℝ) F at H
  rw[D] at H O
  obtain ⟨s,hk,k⟩:=Tests39.turn_flip R.one K
  rw[neg_neg] at hk
  refine roof_unit_block hf H hk O ?_ hi hf' he hu
  apply Tests39.order_flip (fun y h=>k y h.1) _ E
  intro y hy
  have e:=(Tests39.summit_flip (F:=-F) R.one y)
  rw[neg_neg] at e
  exact e.mp hy

theorem RingChange.unit_block (R:S.Outside z i) (hf:S.Loud i F)
    (H:S.RingChange z i ξ n t F) (K:S.RingChange z i (!ξ) n t (-F))
    (O:Orders (crown (S.RingSites z i ξ) F) (asTone n) t (asTone q))
    (E:Orders (crown (S.RingSites z i (!ξ)) (-F)) (asTone n) t (-asTone q))
    (hi:S.row i x=0) (hf':F x=0) (he:n x=0) (hu:q x=1):False:=by
  cases ξ
  · exact H.unit_aux R hf K O E hi hf' he hu
  have e:asTone (-q)= -asTone q:=by
    apply AddMonoidHom.ext;intro v;rw[asTone_at,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,
      asTone_at,Int.cast_neg]
  exact RingChange.unit_aux (x:=-x) (q:=-q) R hf.rev K (by rw[neg_neg];exact H)
    (by rw[e];exact E) (by rw[e,neg_neg,neg_neg];exact O)
    (by simp[hi]) (by simp[hf']) (by simp[he]) (by simp[hu])

end Oda.Concrete.Smooth

