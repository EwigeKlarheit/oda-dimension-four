import P19

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}
namespace Square
variable (F : Square S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F

variable [Fintype α] (R : S.Outside z i)
include R

theorem other (j : Fin 8) (hj : j≠0 ∧ j≠3 ∧ j≠5 ∧ j≠7) :
    B (F.l j)=(!β) := by
  have hm : ¬ B (F.l j)=β := by
    intro m
    let d : Fin 5 → Fin 8 := ![0,3,5,7,j]
    have hd : Function.Injective d := by
      intro u v h
      apply (show ∀ a b, d a=d b → a=b by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [d] <;> omega) _ _ h
    have hc (u : Fin 5) : B (F.l (d u))=β := by
      fin_cases u <;> simp [d,F.b0,F.b3,F.b5,F.b7,m]
    let f : Fin 5 → {a//B a=β} := fun u=>⟨F.l (d u),hc u⟩
    have h := Fintype.card_le_of_injective f (fun a b e=>
      hd (F.inj (congrArg Subtype.val e)))
    rw [Fintype.card_fin,A.quartet R] at h
    omega
  exact (show ∀ u v:Bool, (¬u=v) → u=(!v) by decide) _ _ hm

/-- §40 from the oriented contact placement, (142), and only the
two weak site conclusions of §39. Both choices of the smooth color are
covered by the same argument. No pre-normalized tests, layer-one points,
or local shape information are additional hypotheses. -/
theorem exclude (W : F.Band z) (U : F.Reach z d) (L : F.Lift z) : False := by
  obtain ⟨x,hx,h⟩ := F.below A R
  obtain ⟨y,hy,hk,hj⟩ := U
  obtain ⟨ea,eb,ec,ed,_,_⟩ := F.narrow A W hx h hy hk hj
  subst a;subst b;subst c;subst d
  have U : F.Reach z 2 := ⟨_,hy,hk,hj⟩
  have hw : S.LowSite z i β (o+e-r-r-s) := (F.minus A W U hx h) ▸ hx
  have h₁ := F.true_01 A R W U hw (F.other A R 1 (by decide)) (F.other A R 2 (by decide))
  have h₂ := F.five.ten A R F.axes.re h₁ hw
  obtain ⟨v,hv,_,above⟩ := F.lift A W U hw L
  have m := (F.low A W U hw h₂ h₁).maximum R.one hv
  simp only [ji,ui,xi,yi,zi] at above
  simp only [AddMonoidHom.add_apply,AddMonoidHom.sub_apply,map_add,map_sub,F.axes.ue,
    F.axes.uf,F.axes.ug,F.axes.we,F.axes.wf,F.axes.wg,F.axes.ne,F.axes.nf,F.axes.ng] at m
  omega

end Square
end LastForty

end Oda.Concrete.Smooth
