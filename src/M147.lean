import M146

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Team.some_actual [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (j:I): ∃a,B a=false ∧ 0≤S.sl j (X a):=by
  obtain ⟨a,b,ab⟩ : ∃a b:{a:α//B a=false}, a≠b:=by
    have h:Nontrivial {a:α//B a=false}:= Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [A.quartet R false];decide)
    exact exists_pair_ne _
  have aux (a b:{a:α//B a=false}) (hne:a≠b) (hle:S.row j (X a)≤S.row j (X b)):
      0≤S.sl j (X a):=by
    obtain ⟨x,hx,he⟩:=A.level_reach R (show b.val≠a.val from
      fun h=>hne (Subtype.ext h.symm)) hle
    rw[a.property] at hx
    have h:=(S.sl_iff x).mp (Zone.bot_equiv.mp hx).1 j
    unfold sl at h ⊢;omega
  rcases le_total (S.row j (X a)) (S.row j (X b)) with h|h
  · exact ⟨a,a.property,aux a b ab h⟩
  exact ⟨b,b.property,aux b a ab.symm h⟩

theorem Eight.center [Fintype α] [Nonempty α] (A:S.Eight z i B N T X) (R:S.Outside z i)
    (rev:α→α) (opp:∀a,B (rev a)= !B a) (h:∀a,X a+X (rev a)=y):
    ∃x w:L4,S.Zone z i false (embed x) ∧ S.Zone z i false (embed w) ∧ x+w=y:=by
  have hs(j:I)(a:α):S.D y j=S.sl j (X a)+S.sl j (X (rev a)):=by
    rw[←h a];unfold D sl;rw[map_add];ring
  have hd(j:I):0≤S.D y j:=by
    obtain ⟨a,e,g⟩:=A.toTeam.some_actual R j
    rw[hs j a];exact add_nonneg g ((S.sl_iff _).mp (A.home _ (by rw[opp,e];rfl)) j)
  obtain ⟨a⟩:=‹Nonempty α›
  have hi:S.D y i=0:=by rw[hs i a,(A.hit a).fit.1,(A.hit (rev a)).fit.1,zero_add]
  obtain ⟨x,w,hx,hw,e⟩:=split_boundary hd hi
  have h₁:=(S.sl_iff x).mp hx i
  have h₂:=(S.sl_iff w).mp hw i
  have h₃ : S.sl i x+S.sl i w=0:=by
    rw[←e] at hi
    unfold D at hi;rw[map_add] at hi;unfold sl;omega
  exact ⟨x,w,Zone.bot_equiv.mpr ⟨hx,by omega⟩,Zone.bot_equiv.mpr ⟨hw,by omega⟩,e⟩

end Oda.Concrete.Smooth

