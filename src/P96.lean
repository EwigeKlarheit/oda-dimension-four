import P95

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
variable {δ : Bool} (p : F.Extreme δ)

omit [Fintype I] in
theorem top_coords (x : L4) :
    (F.top p).zi x=1-F.zi x ∧
    (F.top p).xi x=F.ui x+c*(1-F.zi x) ∧
    (F.top p).yi x= -F.ti x+a*(1-F.zi x)+F.zi x := by
  simp only [ui,ti,xi,yi,zi,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.neg_apply,AddMonoidHom.smul_apply,map_add,map_zsmul,
    F.axes.ne,F.axes.nf,F.axes.ng,F.axes.ue,F.axes.uf,F.axes.ug,
    F.axes.we,F.axes.wf,F.axes.wg]
  simp only [zsmul_eq_mul,Int.cast_id]
  refine ⟨?_,?_,?_⟩
  · ring
  · ring
  linear_combination F.det.det

omit [Fintype I] in
theorem inverse_coords (x : L4) :
    F.xi x=a*(F.top p).xi x+c*(F.zi x-(F.top p).yi x) ∧
    F.yi x=b*(F.top p).xi x+d*(F.zi x-(F.top p).yi x)+1-F.zi x := by
  obtain ⟨_,u,v⟩ := F.top_coords p x
  rw [u,v]
  constructor
  · linear_combination -(F.xy x).1
  linear_combination -(F.xy x).2+(1-F.zi x)*F.det.det

omit [Fintype I] in
theorem top_extreme : (F.top p).Extreme β := ⟨F.b0,F.b3,F.b2,F.b1⟩

include p
omit [Fintype I] in
theorem exchange_extreme : F.exchange.Extreme δ := ⟨p.2.1,p.1,p.2.2.1,p.2.2.2⟩

omit [Fintype I] in
theorem complement_extreme : F.complement.Extreme δ := ⟨p.2.1,p.1,p.2.2.2,p.2.2.1⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
