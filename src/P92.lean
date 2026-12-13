import P91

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

omit [Fintype I] in
theorem complement_coords (x : L4) :
    F.complement.zi x=F.zi x ∧
      F.complement.xi x=1+F.zi x*(a+c-1)-F.xi x ∧
      F.complement.yi x=1+F.zi x*(b+d-1)-F.yi x := by
  simp only [xi,yi,zi,AddMonoidHom.add_apply,AddMonoidHom.neg_apply,
    AddMonoidHom.smul_apply,map_add,zsmul_eq_mul,Int.cast_id,F.axes.ne,F.axes.nf,
    F.axes.ue,F.axes.uf,F.axes.we,F.axes.wf]
  refine ⟨?_,?_,?_⟩ <;> ring

omit [Fintype I] in
theorem complement_band (W : F.exchange.Band z) : F.complement.Band z := by
  intro x hx hz
  obtain ⟨g,u,v⟩ := F.complement_coords x
  rw [g] at hz
  rcases W _ hx hz with h|h
  · left
    change F.zi x=0 ∧ F.yi x≤0 ∧ 1≤F.xi x at h
    unfold Diagonal.W
    rw [g,u,v,h.1,zero_mul,zero_mul]; omega
  right
  change F.zi x≤0 ∧ 1≤F.yi x ∧ F.xi x≤F.zi x*(c+a-1) at h
  rw [add_comm c] at h
  unfold Diagonal.D
  rw [g,u,v]
  omega

end Diagonal
end LastForty

end Oda.Concrete.Smooth
