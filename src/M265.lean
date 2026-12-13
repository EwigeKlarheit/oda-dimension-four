import M264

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

structure Couplet (S:Smooth V I) (z:L4) (i:I) (ξ:Bool) (n:L4→+ℤ) (t:ℤ)
    (F:Tone) (x₀ x₁ y₀ y₁:L4):Prop where
  c₁:S.March z i ξ n t F x₀ x₁
  c₂:S.March z i (!ξ) n t (-F) y₀ y₁
  flat:(F x₀=F x₁ ∧ F y₀=F y₁) ∨ x₁-x₀=y₁-y₀

theorem RingChange.couplet (R:S.Outside z i) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) n t (-F)) (hf:S.Loud i F) (G:Tone) :
    ∃x₀ x₁ y₀ y₁,S.Couplet z i ξ n t F x₀ x₁ y₀ y₁ ∧
      drift n y₀ y₁ G≤drift n x₀ x₁ G:=by
  suffices h:∀{F G:Tone},S.RingChange z i false n t F→
      S.RingChange z i true n t (-F) →S.Loud i F→
      ∃x₀ x₁ y₀ y₁,S.Couplet z i false n t F x₀ x₁ y₀ y₁ ∧
      drift n y₀ y₁ G≤drift n x₀ x₁ G by
    cases ξ
    · exact h K M hf
    obtain ⟨a,b,c,d,J,e⟩:=h (G:=-G) M (by rw[neg_neg];exact K) hf.rev
    rw[drift_neg,drift_neg,neg_le_neg_iff] at e
    refine ⟨c,d,a,b,⟨by have w:=J.c₂;rw[neg_neg] at w;exact w,J.c₁,?_⟩,e⟩
    rcases J.flat with ⟨p,q⟩|p
    · simp only [AddMonoidHom.neg_apply,neg_inj] at p q;exact .inl ⟨q,p⟩
    exact .inr p.symm
  intro F G h k g
  obtain ⟨a,b,c,d,J,e⟩:=RingChange.join_step rfl R h (k.back (m:=-n) rfl rfl) g G
  change 0≤drift n a b G+drift (-n) c d G at e
  rw[drift_reverse rfl] at e
  refine ⟨a,b,d,c,⟨J.left,J.right.rev (neg_neg _).symm (by omega),?_⟩,by linarith⟩
  exact J.flat.imp_left fun p=>⟨p.1,p.2.symm⟩

end Oda.Concrete.Smooth

