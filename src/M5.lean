import M4

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Team.inj (A:S.Team z i B N T X) (M:S.Board v i j h k) :
    Function.Injective (fun a=>S.shade j h k (X a)):=by
  intro a b e
  obtain ⟨m,hm,he⟩:=M.middle (A.hit a).fit.1 (A.hit b).fit.1 e
  exact A.bars.strict (A.hit a) (A.hit b) hm he

theorem Team.upper [Fintype α] (A:S.Team z i B N T X) : Fintype.card α≤8:=by
  obtain ⟨_,_,_,_,M⟩:=S.basis_at i
  simpa using Fintype.card_le_of_injective _ (A.inj M)

theorem Team.card [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) :
    Fintype.card α=8:=le_antisymm A.upper (A.lower R)

theorem Team.codes [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (M:S.Board v i j h k) (x:L4) : ∃a,S.shade j h k (X a)=S.shade j h k x:=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨A.inj M,by simp [h₀]⟩ |>.2

theorem Team.pair [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (F:S.Contact i N T a x):∃m:L4,S.Contact i N T a m ∧ m+m=x+X a:=by
  obtain ⟨_,_,_,_,M⟩:=S.basis_at i
  obtain ⟨b,hb⟩:=A.codes h₀ M x
  obtain ⟨m,hm,he⟩:=M.middle F.fit.1 (A.hit b).fit.1 hb.symm
  have :=A.bars.strict F (A.hit b) hm he
  subst b
  have eq(l):N l m+N l m=N l x+N l (X a):=by rw [←map_add,he,map_add]
  refine ⟨m,⟨⟨hm,?_⟩,?_⟩,he⟩
  · intro l hl
    have :=eq l;have :=F.fit.2 l hl;have :=(A.hit a).fit.2 l hl;omega
  have :=eq a;have :=F.eq;have :=(A.hit a).eq;omega

end Oda.Concrete.Smooth

