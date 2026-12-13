import P171

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}

namespace Sheet
variable (F : Sheet S i B X β o e r s H P Q m)

variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

theorem pairs (h : Balanced B X) :
    (B (F.l 4)=β ∧ B (F.l 5)=(!β) ∨ B (F.l 4)=(!β) ∧ B (F.l 5)=β) ∧
    (B (F.l 6)=β ∧ B (F.l 7)=(!β) ∨ B (F.l 6)=(!β) ∧ B (F.l 7)=β) := by
  have p := h _ _ (F.width A R) _ _ _ _ (F.first A R).block
  have q := h _ _ (F.width A R).flip _ _ _ _ (F.next A R).block
  change (B (F.l 0)).toNat+(B (F.l 4)).toNat+(B (F.l 1)).toNat+(B (F.l 5)).toNat=2 at p
  change (B (F.l 2)).toNat+(B (F.l 6)).toNat+(B (F.l 3)).toNat+(B (F.l 7)).toNat=2 at q
  rw [F.b0,F.b1] at p
  rw [F.b2,F.b3] at q
  exact (show ∀a b c d e : Bool,
    a.toNat+b.toNat+(!a).toNat+c.toNat=2 → (!a).toNat+d.toNat+a.toNat+e.toNat=2 →
    (b=a ∧ c=(!a) ∨ b=(!a) ∧ c=a) ∧ (d=a ∧ e=(!a) ∨ d=(!a) ∧ e=a) by decide)
    _ _ _ _ _ p q

theorem many (h₅ : B (F.l 5)=β) (h₇ : B (F.l 7)=β) : False := by
  have G : Grid S i B X β o e r s H P Q 1 0 m 1 :=
    ⟨F.axes,by decide,by decide,F.hm,by decide,by ring,F.l,F.inj,F.p0,F.p1,F.p2,F.p3,F.p4,
      by rw [one_smul,zero_smul,add_zero];exact F.p5,
      by rw [one_smul];exact F.p6,
      by rw [one_smul,zero_smul,add_zero,one_smul];exact F.p7,
      F.b0,F.b3,h₅,h₇⟩
  exact G.caseII A R

theorem opposite (h₅ : B (F.l 5)=β) (h₆ : B (F.l 6)=β) : False := by
  have G : Checker S i B X β o e r s H P Q m :=
    ⟨F.axes,F.hm,F.l,F.inj,F.p0,F.p1,F.p2,F.p3,F.p4,F.p5,F.p6,F.p7,F.b0,F.b3,h₅,h₆⟩
  exact G.caseI A R

theorem impossible (h : Balanced B X)
    (none : ∀{n m : L4 →+ ℤ} {t s : ℤ} {P : Pane X n t} {Q : Pane X m s}
      {ξ : Bool}, ¬Curb B P Q ξ) : False := by
  obtain ⟨p,q⟩ := F.pairs A R h
  rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rcases q with ⟨c,d⟩|⟨c,d⟩
  · exact F.refl.many A R c a
  · have L : Curb B (F.first A R) (F.next A R) (!β) := by
      refine ⟨F.width A R,rfl,rfl,?_,?_⟩
      · rw [Pane.Duo,Bool.not_not]
        exact ⟨F.b0,a,F.b1,b⟩
      rw [Bool.not_not]
      exact ⟨F.b2,c,F.b3,d⟩
    exact none L
  · exact F.opposite A R b c
  exact F.many A R b d

end Sheet
end LastForty

end Oda.Concrete.Smooth
