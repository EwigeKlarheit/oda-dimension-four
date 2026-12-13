import P138

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem not_three {j k l : Fin 8}
    (hd : Function.Injective (![1,2,j,k,l] : Fin 5 → Fin 8))
    (h : B (F.l j)=(!β) ∧ B (F.l k)=(!β) ∧ B (F.l l)=(!β)) : False := by
  let d : Fin 5 → Fin 8 := ![1,2,j,k,l]
  have hc (u : Fin 5) : B (F.l (d u))=(!β) := by
    fin_cases u <;> simp [d,F.b1,F.b2,h.1,h.2.1,h.2.2]
  let f : Fin 5 → {a//B a=(!β)} := fun u=>⟨F.l (d u),hc u⟩
  have g := Fintype.card_le_of_injective f (fun a b e=>
    hd (F.inj (congrArg Subtype.val e)))
  rw [Fintype.card_fin,A.quartet R] at g
  omega

omit A F R [Fintype α] [Fintype I] in
theorem alternatives : ∀ a b c d β : Bool,
    ((b=β ∧ d=β) ∨ (a=β ∧ c=β) ∨ (c=β ∧ d=β) ∨ (a=β ∧ b=β)) ∨
    (c=β ∧ b=β ∧ a=(!β) ∧ d=(!β)) ∨
    (c=(!β) ∧ b=(!β) ∧ a=(!(!β)) ∧ d=(!(!β))) ∨
    (a=(!β) ∧ b=(!β) ∧ c=(!β)) ∨ (a=(!β) ∧ b=(!β) ∧ d=(!β)) ∨
    (a=(!β) ∧ c=(!β) ∧ d=(!β)) ∨ (b=(!β) ∧ c=(!β) ∧ d=(!β)) := by decide

/-- No bottom diagonal for any positive orientation of nonshared steps,
irrespective of which actual body carries the equal-corner test pair. -/
theorem impossible : False := by
  rcases alternatives (B (F.l 4)) (B (F.l 5)) (B (F.l 6)) (B (F.l 7)) β with
    h|h|h|h|h|h|h
  · exact F.no_adjacent A R h
  · exact F.no_same A R h
  · exact F.no_opposite A R h
  · exact F.not_three A R (j:=4) (k:=5) (l:=6) (by decide) h
  · exact F.not_three A R (j:=4) (k:=5) (l:=7) (by decide) h
  · exact F.not_three A R (j:=4) (k:=6) (l:=7) (by decide) h
  exact F.not_three A R (j:=5) (k:=6) (l:=7) (by decide) h

end Diagonal
end LastForty

end Oda.Concrete.Smooth
