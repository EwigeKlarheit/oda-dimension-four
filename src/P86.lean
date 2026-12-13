import P85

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

open Ridge38

theorem pit (hw : F.peak z w) (lo : F.LowerPair) (W : F.Band z) :
    Pit (S.zoneSites z i β) H (F.across w) Q w := by
  obtain ⟨T⟩ := F.rows A
  have h := hw.1
  obtain ⟨h₀,h₁,h₂⟩ := h.2
  have he : H w=H o := sub_eq_zero.mp h₀
  refine ⟨h.1,?_,?_,?_⟩
  · obtain ⟨y,hy,hl⟩ := F.below A R
    exact ⟨y,hy,(sub_neg.mp hl).trans_eq he.symm⟩
  · intro x hx hz
    have h₀ : F.zi x=0 := sub_eq_zero.mpr (hz.trans he)
    have hl : F.xi w≤F.xi x ∧ F.yi x≤F.yi w := by
      rcases W x hx h₀.le with a|a
      · exact hw.2 _ hx a
      have ht := a.2.2
      rw [h₀,zero_mul] at ht
      exact ⟨h₁.trans (zero_le_one.trans a.2.1),ht.trans (zero_le_one.trans h₂)⟩
    have t := (F.axes_val h.2 x).2.1
    unfold count xx at t;rw [h₀,zero_mul] at t
    refine ⟨by linarith only [hl.1,t],by have := hl.2;unfold yi at this;omega,?_⟩
    intro eh eq
    have l := (F.new_axes w).expand (x-w) (by
      have g := (Zone.shelf hx).trans (Zone.shelf h.1).symm
      unfold sl at g;rw [map_sub];omega)
    rw [map_sub,map_sub,map_sub,sub_eq_zero.mpr eh,sub_eq_zero.mpr eq,
      sub_eq_zero.mpr hz,zero_smul,zero_smul,zero_smul,zero_add,zero_add] at l
    exact sub_eq_zero.mp l
  intro x hx hx' y hy hy'
  have hl : F.zi x<0 := sub_neg.mpr (hx'.trans_eq he)
  have hh : 0<F.zi y := sub_pos.mpr (he.symm.trans_lt hy')
  have hd := (W x hx hl.le).resolve_left (fun h=>hl.ne h.1)
  obtain ⟨u,v₀,alt⟩ := T.segment hx hl hd hy hh ((F.high A lo hy hh).imp_left
    (fun h=>le_trans (show 1≤F.zi y from hh) h))
  have hk := (sub_pos.mpr (hl.trans hh)).le
  have ex := mul_nonpos_of_nonneg_of_nonpos hk h₁
  have ey := le_mul_of_one_le_right hk h₂
  simp only [Ridge38.det,(F.axes_val h.2 _).1,(F.axes_val h.2 _).2.1,
    (F.axes_val h.2 _).2.2,xx,yy]
  rcases alt with p|p <;> refine ⟨?_,?_,?_⟩ <;> linarith only [u,v₀,hk,ex,ey,p,hl]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
