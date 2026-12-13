import P62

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

def opposite (β : Bool) (x : L4) := if β then -x else x
def objective (β : Bool) (G : Tone) := if β then -G else G

omit [Fintype I] in
theorem axes_rev (U : S.Triad i H e r s P Q) (β : Bool) :
    S.Triad i (rev β H) (opposite β e) (opposite β r) (opposite β s) (rev β P) (rev β Q) := by
  cases β
  · exact U
  obtain ⟨re,rf,rg,ne,nf,ng,ue,uf,ug,we,wf,wg,expand⟩ := U
  constructor <;> simp only [opposite,rev,if_true,map_neg,AddMonoidHom.neg_apply,
    re,rf,rg,ne,nf,ng,ue,uf,ug,we,wf,wg,neg_zero,neg_neg]
  intro x hx
  rw [neg_smul,neg_smul,neg_smul,smul_neg,smul_neg,smul_neg,neg_neg,neg_neg,neg_neg]
  exact expand _ hx

theorem val_back (z : L4) (β : Bool) (F : Tone) (x w : L4) :
    objective β F x-objective β F (back z β w)= F (back z β x)-F w := by
  cases β
  · rfl
  simp only [objective,back,if_true,map_sub,AddMonoidHom.neg_apply];ring

theorem det_rev (z : L4) (β : Bool) (H P : L4 →+ ℤ) (x y w : L4) :
    det (rev β H) (rev β P) (back z β w) x y = det H P w (back z β x) (back z β y) := by
  simp only [det,count,back_diff]

omit [Fintype I] in
theorem Pit.back (one : S.D z i=1) (M : Pit (S.zoneSites z i β) H P Q w) :
    Pit (S.deck i (if β then 1 else 0)) (rev β H) (rev β P) (rev β Q) (LowChart.back z β w) := by
  have e (R : L4 →+ ℤ) (x) := back_diff z β R x w
  refine ⟨(zone_layer one _ _).mp M.base,?_,?_,?_⟩
  · obtain ⟨x,hx,hg⟩ := M.down
    refine ⟨_,(zone_layer one _ _).mp hx,?_⟩
    have h := e H (LowChart.back z β x)
    rw [back_back] at h;omega
  · intro x hx he
    have h₁ := e H x;have h₂ := e P x;have h₃ := e Q x
    obtain ⟨hp,hq,hu⟩ := M.flat _ ((layer_zone one _ _).mp hx) (by omega)
    refine ⟨by omega,by omega,fun a b=>?_⟩
    have hm := congrArg (LowChart.back z β) (hu (by omega) (by omega))
    rwa [back_back] at hm
  intro x hx hl y hy hh
  have h₁ := e H x;have h₂ := e H y
  rw [det_rev,det_rev,show count (rev β H) (LowChart.back z β w) y =
    count H w (LowChart.back z β y) from h₂]
  exact M.cross _ ((layer_zone one _ _).mp hx) (by omega) _
    ((layer_zone one _ _).mp hy) (by omega)

end Ridge38

end Oda.Concrete.Smooth
