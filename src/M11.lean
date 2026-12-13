import M10

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

structure Eight (S:Smooth V I) (z:L4) (i:I) (B:α→Bool) (N:α→L4 →+ ℤ)
    (T:α→ℤ) (X:α→L4) : Prop extends S.Team z i B N T X where
  home : ∀a,B a=true→Site V 1 (X a)

omit [Fintype I] in
theorem Eight.reindex (A:S.Eight z i B N T X) (e:β≃α):
    S.Eight z i (B ∘ e) (N ∘ e) (T ∘ e) (X ∘ e):=by
  refine ⟨⟨⟨fun a=>A.valid (e a),?_⟩,fun a=>⟨⟨(A.hit (e a)).fit.1,?_⟩,(A.hit (e a)).eq⟩⟩,
    fun a=>A.home (e a)⟩
  · intro x hx
    obtain ⟨a,ha⟩:=A.bars _ hx
    exact ⟨e.symm a,by simp [ha]⟩
  exact fun b hb=>(A.hit (e a)).fit.2 (e b) (fun h=>hb (e.injective h))

theorem Seal.finish [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i)
    (H:∀a,B a=true→∃x,S.Contact i N T a x ∧ Site V 1 x):
    ∃ (B':Fin 8→Bool),∃N' T' X',S.Eight z i B' N' T' X' :=by
  obtain ⟨G,hg,A'⟩:=A.core R
  have h₀:Fintype.card G=8:=by simpa using hg
  obtain ⟨W,X',hw,U⟩:=A'.complete (A'.need R h₀.le)
  have J:S.Eight z i (fun a:G=>B a) (fun a:G=>N a) W X':=by
    refine ⟨U,?_⟩
    intro a ha
    obtain ⟨x,F,hx⟩:=H a ha
    have F':S.Contact i (fun a:G=>N a) (fun a:G=>T a) a x:=
      ⟨⟨F.fit.1,fun b hb=>F.fit.2 _ (fun h=>hb (Subtype.ext h))⟩,F.eq⟩
    rwa [←U.only h₀ (F'.keep hw U.bars)]
  exact ⟨_,_,_,_,J.reindex (Fintype.equivFinOfCardEq h₀).symm⟩

end Oda.Concrete.Smooth

