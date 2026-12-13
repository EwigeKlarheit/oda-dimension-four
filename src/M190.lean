import M189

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

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


theorem strides_tied (R:S.Outside z i) (hf:S.Loud i F)
    (H:Turns (S.deck i 0) U r F) (K:Turns (S.deck i 1) U s F)
    (G:Tone): ∃a b,S.Tied z i F U G r s a b:=by
  obtain ⟨v,j,h,k,D⟩:=loud_roof hf
  rcases stride_compare (H.crown_rise (S.finite_deck _ _))
    (K.crown_rise (S.finite_deck _ _)) G with ⟨a,ha,b,hb,hg⟩|⟨W,ox,oy⟩
  · have l: Summit (S.deck i 0) F a.1:=ha.1.1
    have m: Summit (S.deck i 0) F a.2:=ha.2.1
    have n: Summit (S.deck i 1) F b.1:=hb.1.1
    have o: Summit (S.deck i 1) F b.2:=hb.2.1
    exact ⟨a,b,⟨⟨summit_curtain l,ha.1.2⟩,⟨summit_curtain m,ha.2.2⟩⟩,
      ⟨⟨summit_curtain n,hb.1.2⟩,⟨summit_curtain o,hb.2.2⟩⟩,
      D.crown_gap R l n,D.crown_gap R l o,D.crown_gap R m n,D.crown_gap R m o,hg,
      .inl ⟨le_antisymm (m.2 _ l.1) (l.2 _ m.1),le_antisymm (o.2 _ n.1) (n.2 _ o.1)⟩⟩
  have e:=(D.facets H K ox oy).1
  have ha:=ox;rw[e 0 (.inl rfl)] at ha
  have hb:=oy;rw[e 1 (.inr rfl)] at hb
  obtain ⟨a,ha,b,hb,hg⟩:=dovetail_pos (D.flank.coincidence R
    (D.facet (.inl rfl) H) (D.facet (.inr rfl) K) ha hb)
  have l:=D.curtain H K ox oy (.inl rfl) ha.1.1
  have m:=D.curtain H K ox oy (.inl rfl) ha.2.1
  have n:=D.curtain H K ox oy (.inr rfl) hb.1.1
  have o:=D.curtain H K ox oy (.inr rfl) hb.2.1
  exact ⟨a,b,⟨⟨l,ha.1.2⟩,⟨m,ha.2.2⟩⟩,⟨⟨n,hb.1.2⟩,⟨o,hb.2.2⟩⟩,
    D.shelf_gap R H K ox oy ha.1.1 hb.1.1,D.shelf_gap R H K ox oy ha.1.1 hb.2.1,
    D.shelf_gap R H K ox oy ha.2.1 hb.1.1,D.shelf_gap R H K ox oy ha.2.1 hb.2.1,
    (grade_same hg U G).ge,.inr hg⟩

end Oda.Concrete.Smooth

