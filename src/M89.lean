import M88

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

theorem Orders.sub {D:Set L4} (O:Orders A U r F) (h:D⊆A):Orders D U r F:=
  fun _ hx _ hy=>O _ ⟨h hx.1,hx.2⟩ _ ⟨h hy.1,hy.2⟩

theorem Turns.restrict {D:Set L4} (H:Turns A U r Q) (h:D⊆A) (keep:∀x,Summit A Q x→x∈D):
    Turns D U r Q:=by
  obtain ⟨⟨x,hx,ha⟩,y,hy,hb⟩:=H
  exact ⟨⟨x,⟨keep _ hx,fun y hy=>hx.2 y (h hy)⟩,ha⟩,y,
    ⟨keep _ hy,fun x hx=>hy.2 x (h hx)⟩,hb⟩

theorem Turns.rise (H:Turns A U r Q) (hf:A.Finite):Rise A U r:=by
  obtain ⟨⟨x,hx,ha⟩,y,hy,hb⟩:=H
  exact ⟨hf,⟨x,hx.1,ha⟩,⟨y,hy.1,hb⟩⟩

omit [Fintype I] in
theorem plank_deck (S:Smooth V I) (i j:I) (t u:ℤ):S.plank i j t u⊆S.deck i t :=
  fun _ h=>⟨h.1,h.2.1⟩

namespace Roof
variable (M:S.Roof v i j h k Q)
include M

theorem facet (ht:t=0 ∨ t=1) (hx:Turns (S.deck i t) U r Q):
    Rise (S.plank i j t 0) U r:=by
  refine (hx.restrict (S.plank_deck i j t 0) ?_).rise (S.plank_fin _ _ _ _)
  exact fun x hx=>⟨hx.1.1,hx.1.2,(M.flats ht hx).1⟩

end Roof

theorem common_plane (HA:Rise (S.deck i 0) U r) (HE:Rise (S.deck i 1) U s)
    (OA:Orders (S.deck i 0) U r F) (OE:Orders (S.deck i 1) U s (-F)):
    ∃j,S.Flank i j ∧ Rise (S.plank i j 0 0) U r ∧ Rise (S.plank i j 1 0) U s:=by
  obtain ⟨Q,hq,h₁,h₂⟩:=S.conflict i HA HE OA OE
  obtain ⟨_,j,_,_,M⟩:=loud_roof hq
  exact ⟨j,M.flank,M.facet (.inl rfl) h₁,M.facet (.inr rfl) h₂⟩

end Oda.Concrete.Smooth

