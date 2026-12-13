import P14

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

omit [Fintype I] in
theorem lower_edge (U : F.Reach z d) (hx : S.LowSite z i β x) (h : F.D x) :
    F.xi x=1 ∧ F.yi x=F.zi x*(b+d-1) := by
  obtain ⟨y,hy,hk,hj⟩ := U
  obtain ⟨R,_,_,he⟩ := F.tests A hy hk hj
  obtain ⟨hz,hn,hq⟩ := h
  have hh := R.low_site (j:= -F.zi x) (p:=F.xi x-1) (q:=F.zi x*(b+d-1)-F.yi x)
    (by omega) (by omega) (by omega) (by
      rw [neg_neg,show (1+(F.xi x-1))=F.xi x by ring,
        show -F.zi x*(b+d-1)+(F.zi x*(b+d-1)-F.yi x)= -F.yi x by ring]
      simp only [mul_neg,←sub_eq_add_neg,sub_neg_eq_add]
      simpa only [ui,ti] using (he _ hx).1)
  omega

omit [Fintype I] in
theorem narrow (W : F.Band z) (hx : S.LowSite z i β x) (h : F.zi x<0)
    {y : L4} (hy : S.LowSite z i β y) (hk : 1≤F.zi y) (hj : d<F.ji y) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=2 ∧ F.zi x= -1 ∧ 3*(F.zi y-1)<2*F.ti y := by
  obtain ⟨R,h₁,h₂,he⟩ := F.tests A hy hk hj
  have hD := (W _ hx h.le).resolve_left (fun hw=>h.ne hw.1)
  obtain ⟨p,q⟩ := F.lower_edge A ⟨_,hy,hk,hj⟩ hx hD
  have hu : F.ui x=d+c*(-F.zi x*(b+d-1)) := by unfold ui;rw [p,q];ring
  have ht : F.ti x= -b-a*(-F.zi x*(b+d-1)) := by unfold ti;rw [p,q];ring
  obtain ⟨l,u⟩ := he _ hx
  rw [hu,ht] at l u
  obtain ⟨ea,eb,ec,ed,ej,hf⟩ := R.narrow h₁ h₂ (j:= -F.zi x)
    (by omega) (by rwa [neg_neg]) (by rwa [neg_neg])
  exact ⟨ea,eb,ec,ed,by omega,hf⟩

theorem below [Fintype α] (R : S.Outside z i) :
    ∃ x, S.LowSite z i β x ∧ F.zi x<0 := by
  obtain ⟨x,hx,h⟩ := A.strict_reach R (a:=F.l 0) (b:=F.l 3) (n:= -H)
    (F.inj.ne (by decide)) (by
      rw [F.p0,F.p3,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_add,map_add,
        F.axes.ne,F.axes.nf,add_zero,add_zero]) (F.b3.trans F.b0.symm)
    ⟨s,F.axes.rg,by rw [AddMonoidHom.neg_apply,F.axes.ng];decide⟩
  rw [F.b0] at hx
  rw [F.p0,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at h
  exact ⟨x,hx,by unfold zi;omega⟩

end Square
end LastForty

end Oda.Concrete.Smooth
