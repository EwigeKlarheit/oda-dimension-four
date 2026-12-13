import P63

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

open LowChart
variable {β : Bool} {e r s : L4}

theorem Tilt.rev (T : Tilt H P Q F) (β : Bool) :
    Tilt (LowChart.rev β H) (LowChart.rev β P) (LowChart.rev β Q) (objective β F) := by
  cases β
  · exact T
  obtain ⟨a,b,c,h₁,h₂,e⟩ := T
  refine ⟨a,b,c,h₁,h₂,fun x=>?_⟩
  simp only [objective,LowChart.rev,if_true,AddMonoidHom.neg_apply,e,Int.cast_neg]
  ring

omit [Fintype I] in
theorem Turn.pull (one : S.D z i=1) (D : Turn (S.zoneSites z i β) H P Q w F) :
    Turn (S.deck i (if β then 1 else 0)) (rev β H) (rev β P) (rev β Q)
      (back z β w) (objective β F) := by
  have lift (x) (hx : x∈S.zoneSites z i β) (h : H w<H x) (e : F x=F w) :
      back z β x ∈ S.deck i (if β then 1 else 0) ∧ rev β H (back z β w)<rev β H (back z β x) ∧
      objective β F (back z β x)=objective β F (back z β w) ∧
      rev β P (back z β x)-rev β P (back z β w)=P x-P w := by
    have g := val_back z β F (back z β x) w
    have a := back_diff z β H (back z β x) w
    have b := back_diff z β P (back z β x) w
    rw [back_back] at g a b
    exact ⟨(zone_layer one _ _).mp hx,by omega,sub_eq_zero.mp (g.trans (sub_eq_zero.mpr e)),b⟩
  obtain ⟨t,max,⟨x,hx,hx',ex,px⟩,⟨y,hy,hy',ey,py⟩,v,hv,hv',ev,pv⟩ := D
  refine ⟨t.rev β,⟨(zone_layer one _ _).mp max.1,fun y hy=>?_⟩,?_,?_,?_⟩
  · apply sub_nonpos.mp
    rw [val_back]
    exact sub_nonpos.mpr (max.2 _ ((layer_zone one _ _).mp hy))
  · obtain ⟨a,b,c,d⟩ := lift _ hx hx' ex
    exact ⟨_,a,b,c,by omega⟩
  · obtain ⟨a,b,c,d⟩ := lift _ hy hy' ey
    exact ⟨_,a,b,c,by omega⟩
  obtain ⟨a,b,c,d⟩ := lift _ hv hv' ev
  exact ⟨_,a,b,c,by omega⟩

theorem no_zone (one : S.D z i=1) (U : S.Triad i H e r s P Q)
    (M : Pit (S.zoneSites z i β) H P Q w)
    (D : Turn (S.zoneSites z i β) H P Q w F) (E : Turn (S.zoneSites z i β) H P Q w G)
    (hx : x∈S.zoneSites z i β) (mx : F x=F w) (px : P x<P w)
    (hy : y∈S.zoneSites z i β) (my : G y=G w) (py : P w<P y) : False := by
  apply no_turns (by cases β <;> decide) (axes_rev U β) (M.back one) (D.pull one) (E.pull one)
    ((zone_layer one _ _).mp hx) _ _ ((zone_layer one _ _).mp hy)
  · apply sub_eq_zero.mp;rw [val_back,back_back,my,sub_self]
  · have h := back_diff z β P (back z β y) w
    rw [back_back] at h;omega
  · apply sub_eq_zero.mp;rw [val_back,back_back,mx,sub_self]
  have h := back_diff z β P (back z β x) w
  rw [back_back] at h;omega

end Ridge38

end Oda.Concrete.Smooth
