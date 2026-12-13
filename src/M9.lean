import M8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Seal.complete [Fintype α] (A:S.Seal z i B N T)
    (H:∀a,∃x,S.Fit i N T a x):
    ∃T' X,(∀a,T a≤T' a) ∧ S.Team z i B N T' X:=by
  obtain ⟨T',ht,_,hb,hh⟩:=A.bars.stretch (fun _=>True) (fun a _=>H a)
  choose X hx using fun a=>hh a trivial
  exact ⟨T',X,ht,⟨fun a=>(A.valid a).le (ht a),hb⟩,hx⟩

theorem Seal.unique [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i)
    (h₀:Fintype.card α=8) (F:S.Contact i N T a x) (G:S.Contact i N T a y) : x=y:=by
  obtain ⟨_,_,ht,U⟩:=A.complete (A.need R h₀.le)
  exact (U.only h₀ (F.keep ht U.bars)).trans (U.only h₀ (G.keep ht U.bars)).symm

theorem Seal.core [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i) :
    ∃G:Finset α,G.card=8 ∧ S.Seal z i (fun a:G=>B a) (fun a:G=>N a) (fun a:G=>T a):=by
  classical
  let D := fun G:Finset α=>S.Bars i (fun a:G=>N a) (fun a:G=>T a)
  have H:D Finset.univ:=by
    intro x hx;obtain ⟨a,ha⟩:=A.bars x hx
    exact ⟨⟨a,Finset.mem_univ _⟩,ha⟩
  obtain ⟨G,hG,hmin⟩:=Finset.exists_min_image (Finset.univ.filter D) Finset.card
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩
  have A':=A.select G (Finset.mem_filter.mp hG).2
  have hf(a:G):∃x,S.Fit i (fun b:G=>N b) (fun b:G=>T b) a x:=by
    by_contra hn
    have h:D (G.erase a.val):=by
      intro x hx;by_contra! h
      refine hn ⟨x,hx,fun b hb=>h ⟨b,Finset.mem_erase.mpr ⟨?_,b.property⟩⟩⟩
      exact fun e=>hb (Subtype.ext e)
    exact (Finset.card_erase_lt_of_mem a.property).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨_,_,_,U⟩:=A'.complete hf
  exact ⟨G,by simpa using U.card R,A'⟩

end Oda.Concrete.Smooth

