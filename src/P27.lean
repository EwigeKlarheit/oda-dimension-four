import P26

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39
variable {D : L4 → Prop} {τ : ℤ}

variable (A : S.Team z i B N T X) (R : S.Outside z i)
  (K : Gate S z i (B a) H J (X a) τ D)
  (M : Away S z i B X a D)
include A R K M

theorem disk (height : ∀ b, H (X a)≤H (X b)) :
    ∃ W F G : Tone, ∃ r s : ℝ, ConflictAt S z i B X a W F G r s := by
  let HA := rise K R.one
  obtain ⟨W,r,s,hA,hB,HB⟩ := divide K R.one
  obtain ⟨V₁,fr,strict,other⟩ := A.free_test R a (asTone H) (-asTone J)
  obtain ⟨t,ht,l,ta,tb⟩ := disk_turns (V₁:=V₁) (V₂:= -asTone J) HA HB
    (fun x hx=> lt_of_not_ge (fun he=>left_sign A R M fr strict other height
        (HA.cross V₁) hx ((hB x hx.1).mp he)))
    (fun x hx=> (hB x hx.1).mpr (right_sign K (HA.cross _) hx))
  let F := tip (braid V₁ (-asTone J) t) (asTone H) l
  have loud : S.Loud i F := mixed_loud ht.2 fr
  obtain ⟨y,hy,hy'⟩ := tb.2
  have higher := M F loud y hy ((hB y hy.1).mp hy')
  have cm := compare A R K ht strict ta higher
  obtain ⟨G,ord⟩ := order ((zoneSites_finite R.one (B a)).union
    (zoneSites_finite R.one (!B a))) (asTone J) (-asTone H)
  refine ⟨W,F,G,r,s,loud,higher,?_,tb,?_,?_⟩
  · obtain ⟨⟨x,hx,hp⟩,⟨y,hy,hn⟩⟩ := ta
    exact ⟨⟨x,hx,(hA _ hx.1).mpr (Int.cast_lt.mp hp)⟩,y,hy,
      le_of_not_gt (fun h=>hn.not_gt (Int.cast_lt.mpr ((hA _ hy.1).mp h)))⟩
  · intro x hx y hy
    have hp := K.upper _ hx.1.1 ((hA x hx.1.1).mp hx.2)
    have hn := cm _ hy.1 (le_of_not_gt (fun h=>hy.2.not_gt ((hA y hy.1.1).mpr h)))
    exact ord y (.inl hy.1.1) x (.inl hx.1.1) (.inl (Int.cast_lt.mpr (hn.trans_le hp)))
  intro x hx y hy
  have dx : ¬D x := fun h=>hx.2.not_ge ((hB x hx.1).mpr h)
  have dy := (hB y hy.1).mp hy.2
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff]
  apply ord x (.inr hx.1) y (.inr hy.1)
  rcases lt_or_eq_of_le ((K.pos x hx.1 dx).2.trans (K.neg y hy.1 dy).2) with lt|eq
  · exact .inl (Int.cast_lt.mpr lt)
  exact .inr ⟨by rw [asTone_at,asTone_at,eq],neg_lt_neg (Int.cast_lt.mpr
    ((K.gap _ hy.1 dy _ hx.1 dx).resolve_right eq.not_lt))⟩

end Tests39

end Oda.Concrete.Smooth
