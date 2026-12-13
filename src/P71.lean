import P70

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty.Grid
open Oda.Exterior.CaseII
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}
variable {F : Grid S i B X β o e r s H P Q 1 0 m 1}
variable {a b u v w l p q : ℝ}
variable (M : F.Slopes z a b u v w l p q)
open Ridge38
variable {w₀ : L4}

include M
omit [Fintype I] in
theorem Slopes.pit (hw : F.peak z w₀) (h₀ : ¬ F.Xboth z)
    (hd : ∃x, S.LowSite z i β x ∧ F.zi x<0) :
    Pit (S.zoneSites z i β) H (F.across w₀) (-Q) w₀ := by
  have h := hw.1
  have h₁ := M.sw h.1 h.2.1.le h.2.2
  have h₂ := h.2.2
  have he := sub_eq_zero.mp h.2.1
  refine ⟨h.1,?_,?_,?_⟩
  · obtain ⟨y,hy,hl⟩ := hd
    exact ⟨y,hy,(sub_neg.mp hl).trans_eq he.symm⟩
  · intro x hx hz
    have h₀ : F.zi x=0 := sub_eq_zero.mpr (hz.trans he)
    have lo : F.xi x≤F.xi w₀ ∧ F.yi w₀≤F.yi x := by
      rcases le_or_gt (F.yi x) 0 with lt|lt
      · exact hw.2 _ ⟨hx,h₀,lt⟩
      have ht := M.se hx h₀.le lt
      rw [h₀,mul_zero] at ht
      omega
    have a := (F.axes_val h x).2.1
    unfold count xx at a;rw [h₀,mul_zero] at a
    refine ⟨by omega,by simp only [AddMonoidHom.neg_apply];exact neg_le_neg (by
      have := lo.2;unfold yi at this;omega),?_⟩
    intro eh eq
    have e : F.xi x=F.xi w₀ := by omega
    have f : F.yi x=F.yi w₀ := by
      rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at eq
      unfold yi;omega
    have z' := F.axes.expand (x-w₀) (by
      have g := (Zone.shelf hx).trans (Zone.shelf h.1).symm
      unfold sl at g; rw [map_sub];omega)
    unfold xi at e;unfold yi at f
    rw [map_sub,map_sub,map_sub,show P x-P w₀=0 by omega,
      show Q x-Q w₀=0 by omega,sub_eq_zero.mpr hz,zero_smul,zero_smul,zero_smul,
      zero_add,zero_add] at z'
    exact sub_eq_zero.mp z'
  intro x hx hx' y hy hy'
  obtain ⟨u,v₀,alt⟩ := M.segment h₀ hx (sub_neg.mpr (hx'.trans_eq he)) hy
    (sub_pos.mpr (he.symm.trans_lt hy'))
  have hk : 0<F.zi y-F.zi x := by unfold zi;omega
  have ex := le_mul_of_one_le_right hk.le h₁
  have ey := mul_nonpos_of_nonneg_of_nonpos hk.le h₂
  have a₁ : F.zi x<0 := sub_neg.mpr (hx'.trans_eq he)
  simp only [Ridge38.det,(F.axes_val h _).1,(F.axes_val h _).2.1,(F.axes_val h _).2.2,xx,yy]
  rcases alt with p|p <;> refine ⟨?_,?_,?_⟩ <;> linarith only [u,v₀,hk,ex,ey,p,a₁]

end LastForty.Grid

end Oda.Concrete.Smooth
