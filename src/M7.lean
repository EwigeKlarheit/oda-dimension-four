import M6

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
theorem Seal.select (A:S.Seal z i B N T) (G:Finset α)
    (H:S.Bars i (fun a:G=>N a) (fun a:G=>T a)):
    S.Seal z i (fun a:G=>B a) (fun a:G=>N a) (fun a:G=>T a):=⟨fun a=>A.valid a,H⟩

theorem Seal.need [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i) (h₀:Fintype.card α≤8)
    (a:α): ∃x,S.Fit i N T a x:=by
  classical
  let G:Finset α:=Finset.univ.erase a
  by_contra hn
  have H:S.Bars i (fun b:G=>N b) (fun b:G=>T b):=by
    intro x hx
    by_contra! h
    exact hn ⟨x,hx,fun l hl=>h ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩⟩
  have he:=(A.select G H).lower R
  rw [Fintype.card_coe] at he
  have hh:G.card<Finset.univ.card:=Finset.card_erase_lt_of_mem (Finset.mem_univ a)
  rw [Finset.card_univ] at hh
  omega

end Oda.Concrete.Smooth

