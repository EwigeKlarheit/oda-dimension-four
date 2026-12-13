import P30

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

theorem ConflictAt.impossible (A : S.Team z i B N T X) (R : S.Outside z i)
    (law : LocalLaw S i) (M : ConflictAt S z i B X a W F G r s) : False := by
  obtain ⟨loud,⟨b,gt⟩,ta,tb,along,across⟩ := M
  have strict (x) (hx : Summit (S.zoneSites z i (B a)) F x) : F (X a) < F x :=
    A.tone_reach R gt hx
  have org := (A.hit a).fit.1
  cases h : B a
  · rw [h,plain R.one] at ta along strict
    rw [h,Bool.not_false] at tb across
    obtain ⟨s',ty,cut⟩ := turn_flip R.one tb
    rw [neg_neg] at ty
    exact no_safe law loud ta ty (safe_cap (.inl rfl) ta org strict along)
      (safe (order_flip cut (fun x hx=>(flip R.one _).mp hx) across))
  rw [h] at ta along strict
  rw [h,Bool.not_true,plain R.one] at tb across
  obtain ⟨r',tx,cut⟩ := turn_flip R.one ta
  have loud' : S.Loud i (-F) := by
    obtain ⟨x,hx,hq⟩ := loud
    exact ⟨x,hx,neg_ne_zero.mpr hq⟩
  refine no_safe law loud' tb tx (safe across) ?_
  rw [neg_neg]
  apply safe_cap (.inr rfl) tx (w:=z-X a)
  · rw [sl_sub,R.one,org,sub_zero]
  · intro x hx
    have e := strict _ ((summit_flip R.one _).mp hx)
    rw [map_sub] at e
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub];linarith only [e]
  apply order_flip (fun x hx=>cut x hx.1) _ along
  intro x hx
  refine ⟨(flip R.one _).mp hx.1,?_⟩
  have e := hx.2
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub] at e
  rw [map_sub];linarith only [e]

end Tests39

end Oda.Concrete.Smooth
