import P18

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
variable (F : Square S i B X β o e r s H P Q 1 1 1 2)
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem strip (W : F.Band z) (U : F.Reach z 2)
    (hw : S.LowSite z i β (o+e-r-r-s)) (hx : S.LowSite z i β x) (he : F.zi x=0) :
    (F.xi x=0 ∧ F.yi x=1) ∨ (F.xi x=1 ∧ F.yi x=0) := by
  rcases W x hx he.le with h|h
  · rw [F.first A hw hx h]
    left
    simp [xi,yi,F.axes.uf,F.axes.wf]
  obtain ⟨p,q⟩ := F.lower_edge A U hx h
  exact Or.inr ⟨p,by rw [q,he,zero_mul]⟩

omit [Fintype I] in
theorem lift (W : F.Band z) (U : F.Reach z 2)
    (hw : S.LowSite z i β (o+e-r-r-s)) (L : F.Lift z) : F.Reach z 3 := by
  apply L
  · intro x hx he
    have hs := F.strip A W U hw hx he
    unfold ji ui
    omega
  intro x hx he
  rw [F.minus A W U hx he]
  simp only [ji,ui,xi,yi,zi,map_add,map_sub,F.axes.ue,F.axes.uf,F.axes.ug,F.axes.we,
    F.axes.wf,F.axes.wg,F.axes.ne,F.axes.nf,F.axes.ng]
  omega

omit [Fintype I] in
theorem low (W : F.Band z) (U : F.Reach z 2)
    (hw : S.LowSite z i β (o+e-r-r-s)) (hx : S.LowSite z i β (o+e))
    (hy : S.LowSite z i β (o+r)) :
    S.LowEnd z i β (o+e-r-r-s) H P (Q-H-H) (P+P-Q+H) := by
  have eh : H (o+e-r-r-s) = H o-1 := by simp [F.axes.ne,F.axes.nf,F.axes.ng]
  have ep : P (o+e-r-r-s) = P o+1 := by simp [F.axes.ue,F.axes.uf,F.axes.ug]
  have eq : Q (o+e-r-r-s) = Q o-2 := by
    simp only [map_add,map_sub,F.axes.we,F.axes.wf,F.axes.wg];omega
  refine ⟨hw,?_,⟨o+e,hx,?_,?_⟩,⟨o+r,hy,?_,?_⟩,?_,⟨e,F.axes.re,?_⟩,?_⟩
  · intro y h hle
    exact F.minus A W U h (by unfold zi;omega)
  · rw [eh,map_add,F.axes.ne];omega
  · simp only [AddMonoidHom.sub_apply,eq,eh,map_add,F.axes.ne,F.axes.we];omega
  · rw [eh,map_add,F.axes.nf];omega
  · simp only [AddMonoidHom.sub_apply,eq,eh,map_add,F.axes.nf,F.axes.wf];omega
  · intro y h hh
    have hs := F.strip A W U hw h (by unfold zi;omega)
    unfold xi yi at hs
    simp only [AddMonoidHom.sub_apply,ep,eq,eh]
    omega
  · simp [F.axes.ue,F.axes.we,F.axes.ne]
  intro y hy hg
  simp only [AddMonoidHom.add_apply,AddMonoidHom.sub_apply,ep,eq,eh] at hg ⊢
  have h1 : 1≤F.zi y := by
    by_contra! bad
    have hz : F.zi y≤0 := by omega
    rcases hz.eq_or_lt with e|e
    · have hs := F.strip A W U hw hy e
      unfold xi yi at hs
      unfold zi at e;omega
    rw [F.minus A W U hy e,ep,eq,eh] at hg
    omega
  have g : 2 < F.ji y := by unfold ji ui xi yi zi;omega
  have h2 := (F.narrow A W hw (by unfold zi;omega) hy h1 g).2.2.2.2.2
  unfold ti xi yi zi at h2
  unfold zi at h1
  omega

end Square
end LastForty

end Oda.Concrete.Smooth
