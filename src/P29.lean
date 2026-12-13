import P28

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39
variable {W : Tone} {r s : ℝ}

def Safe (S : Smooth V I) (i : I) (t : ℤ) (F W : Tone) (r : ℝ) (G : Tone) :=
  Orders (crown (S.deck i t) F) W r G ∧
  ∀ j, S.Flank i j → (∀t:ℤ,t=0 ∨ t=1 → crown (S.deck i t) F = S.plank i j t 0) →
    Orders (S.plank i j t 0 ∪ S.plank i j t 1) W r G

omit [Fintype I] in
theorem safe (O : Orders (S.deck i t) W r G) : Safe S i t F W r G :=
  ⟨O.sub (fun _ hx=>hx.1),fun _ _ _=>O.sub
    (Set.union_subset (S.plank_deck _ _ _ _) (S.plank_deck _ _ _ _))⟩

theorem safe_cap (ht : t=0 ∨ t=1) (turn : Turns (S.deck i t) W r F)
    (hw : S.sl i w=t) (strict : ∀ x, Summit (S.deck i t) F x → F w < F x)
    (O : Orders (ZoneCap (S.deck i t) F w) W r G) : Safe S i t F W r G := by
  refine ⟨O.sub (fun x hx=>⟨hx.1,(strict x hx).le⟩),?_⟩
  intro j hj eq
  have hu := scale hj (eq 0 (.inl rfl))
  obtain ⟨y,hy,_⟩ := turn.1
  have hp : y∈S.plank i j t 0 := (eq t ht) ▸ (show y∈crown (S.deck i t) F from hy)
  have hs : 0<S.sl j w := lt_of_not_ge (fun h=>(strict _ hy).not_ge
    ((hu y w (hy.1.2.trans hw.symm)).mpr (h.trans_eq hp.2.2.symm)))
  apply O.sub
  rintro x (hx|hx) <;>
    refine ⟨⟨hx.1,hx.2.1⟩,(hu w x (hw.trans hx.2.1.symm)).mpr ?_⟩ <;> rw [hx.2.2] <;> omega

omit [Fintype I] in
theorem no_safe (law : LocalLaw S i) (hf : S.Loud i F)
    (ta : Turns (S.deck i 0) W r F) (tb : Turns (S.deck i 1) W s F)
    (a : Safe S i 0 F W r G) (b : Safe S i 1 F W s (-G)) : False := by
  obtain ⟨j,hj,eq,h⟩ := law hf ta tb a.1 b.1
  exact h ⟨a.2 j hj eq,b.2 j hj eq⟩

end Tests39

end Oda.Concrete.Smooth
