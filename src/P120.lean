import P119

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Tests39
variable {F G W : Tone} {r s : ℝ} {a b : L4} {β : Bool}

theorem flip_cap (one : S.D z i=1) (org : S.sl i a=0)
    (turn : Turns (S.zoneSites z i true) W r F)
    (strict : ∀ x,Summit (S.zoneSites z i true) F x → F a<F x)
    (along : Orders (ZoneCap (S.zoneSites z i true) F a) W r G) :
    ∃r',Turns (S.deck i 1) W r' (-F) ∧ Safe S i 1 (-F) W r' G := by
  obtain ⟨r',tx,cut⟩ := turn_flip one turn
  refine ⟨r',tx,?_⟩
  apply safe_cap (.inr rfl) tx (w:=z-a)
  · rw [sl_sub,one,org,sub_zero]
  · intro x hx
    have e := strict _ ((summit_flip one _).mp hx)
    rw [map_sub] at e
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub];linarith only [e]
  apply order_flip (fun x hx=>cut x hx.1) _ along
  intro x hx
  refine ⟨(flip one _).mp hx.1,?_⟩
  have e := hx.2
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub] at e
  rw [map_sub];linarith only [e]

theorem double_cap (R : S.Outside z i) (loud : S.Loud i F)
    (oa : S.sl i a=0) (ob : S.sl i b=0)
    (ta : Turns (S.zoneSites z i β) W r F)
    (tb : Turns (S.zoneSites z i (!β)) W s (-F))
    (sa : ∀ x,Summit (S.zoneSites z i β) F x → F a<F x)
    (sb : ∀ x,Summit (S.zoneSites z i (!β)) (-F) x → (-F) b<(-F) x)
    (la : Orders (ZoneCap (S.zoneSites z i β) F a) W r G)
    (lb : Orders (ZoneCap (S.zoneSites z i (!β)) (-F) b) W s (-G)) : False := by
  have law : LocalLaw S i := fun h => S.local_planes R h
  cases β
  · rw [plain R.one] at ta sa la
    obtain ⟨s',ty,Y⟩ := flip_cap R.one ob tb sb lb
    rw [neg_neg] at ty Y
    exact no_safe law loud ta ty (safe_cap (.inl rfl) ta oa sa la) Y
  rw [Bool.not_true,plain R.one] at tb sb lb
  obtain ⟨r',tx,X⟩ := flip_cap R.one oa ta sa la
  have loud' : S.Loud i (-F) := by
    obtain ⟨x,hx,hq⟩ := loud
    exact ⟨x,hx,neg_ne_zero.mpr hq⟩
  exact no_safe law loud' tb tx (safe_cap (.inl rfl) tb ob sb lb) (by rw [neg_neg];exact X)

end Tests39

end Oda.Concrete.Smooth
