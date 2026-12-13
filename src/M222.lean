import M221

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

theorem Curb.parallel [Fintype α] (L:Curb B P Q ξ) (A:S.Team z i B N T X) (R:S.Outside z i)
    (h₁:p P.e=0) (h₂:p P.f=1) (h₃:p Q.e=0)
    (h₄:(p Q.f=1 ∧ p (X Q.a)=p (X P.a)) ∨ (p Q.f= -1 ∧ p (X Q.a)=p (X P.a)+1)):False:=by
  have k:=L.mirror
  have low:=fun {δ:Bool} {x:L4} (hx:S.Zone z i δ (embed x)) (he:n x≤t)=>
    L.strip A R hx he h₁ h₂ h₃ h₄
  rcases h₄ with ⟨hf,hh⟩|⟨hf,hh⟩
  · apply A.not_xor R L.D p (p (X P.a)) (!ξ)
    intro δ x hx
    by_cases he:n x≤t
    · rw[(highBit_neg _).mpr (by omega),Bool.false_xor]
      exact low hx he
    have ne:=k.strip A R hx (by rw[L.row,L.base,AddMonoidHom.neg_apply];omega)
      h₃ hf h₁ (.inl ⟨h₂,hh.symm⟩)
    rw[hh,Bool.not_not] at ne
    rw[(highBit_pos _).mpr (by omega),Bool.true_xor]
    simpa only [Bool.not_xor_not] using ne
  have e:p (X P.c)=p (X P.a)+1:=by rw[Pane.f,map_sub] at h₂;omega
  have eq:p (X P.d)=p (X P.c):=by rw[P.d_eq,map_add,map_add,h₁,h₂,e];omega
  obtain ⟨x,hx,hp⟩:=A.level_reach R P.block.cd.symm eq.ge
  rw[L.low.2.2.1] at hx
  have hb:highBit (p x-p (X P.a))=true:=(highBit_pos _).mpr (by omega)
  by_cases he:n x≤t
  · have h:=low hx he;rw[hb,Bool.true_xor,Bool.not_not] at h;exact h rfl
  have ne:=k.strip A R hx (by rw[L.row,L.base,AddMonoidHom.neg_apply];omega)
    (p:=-p) (by simp[h₃]) (by simp[hf]) (by simp[h₁])
    (.inr ⟨by simp[h₂],by simp[hh]⟩)
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,
    (highBit_neg _).mpr (by omega),Bool.false_xor,Bool.not_not] at ne
  exact ne rfl

end Oda.Concrete.Smooth

