import M9

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Seal.need_true [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i)
    (hc:Fintype.card {a//B a=true}≤4) (a:α) (ha:B a=true) : ∃x,S.Fit i N T a x:=by
  classical
  let G:Finset α:=Finset.univ.erase a
  by_contra hn
  have H:S.Bars i (fun b:G=>N b) (fun b:G=>T b):=by
    intro x hx;by_contra! h
    exact hn ⟨x,hx,fun l hl=>h ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩⟩
  have he:=((A.select G H).total R true).1
  let f:{b:G// B b=true}→{b//B b=true}:=fun b=>⟨b.val,b.property⟩
  have hi:Function.Injective f:=fun _ _ e=>Subtype.ext (Subtype.ext (congrArg (fun b:{b//B b=true}=>b.val) e))
  have hs:Function.Surjective f:=(Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective _ hi) (hc.trans he)⟩ |>.2
  obtain ⟨b,hb⟩:=hs ⟨a,ha⟩
  exact (Finset.mem_erase.mp b.val.property).1 (congrArg Subtype.val hb)

theorem Seal.expand_true [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i)
    (hc:Fintype.card {a//B a=true}≤4)
    (E:∀x:L4,S.sl i x=0→ (∀a,B a=false→N a x<T a)→ Site V 1 x):
    ∃W:α→ℤ,S.Seal z i B N W ∧ ∀a,B a=true→∃x,S.Contact i N W a x ∧ Site V 1 x:=by
  obtain ⟨W,hw,hf,hb,hh⟩:=A.bars.stretch (fun a=>B a=true) (A.need_true R hc)
  refine ⟨W,⟨fun a=>(A.valid a).le (hw a),hb⟩,?_⟩
  intro a ha
  obtain ⟨x,F⟩:=hh a ha
  refine ⟨x,F,E x F.fit.1 ?_⟩
  intro b he
  rw [←hf b (by rw [he];decide)]
  exact F.fit.2 b (by rintro rfl;rw [ha] at he;contradiction)

end Oda.Concrete.Smooth

