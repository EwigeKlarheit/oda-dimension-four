import P103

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
variable {p : F.Extreme β} (K : F.Oriented z p) {y : L4}
variable (A : S.Team z i B N T X)
include A F
include K

omit [Fintype I] in
theorem cut_high (hw : S.LowSite z i β w) (h₀ : F.W w) (hv : F.Vtop p y)
    (hx : S.LowSite z i β x) (hz : 1≤F.zi x) (hn : ¬F.Vtop p x) :
    cut H P w y x+(a+c)≤cut H P w y y ∧ cut H Q w y x+(b+d)≤cut H Q w y y := by
  obtain ⟨l,g,_⟩ := F.top_coords p w
  rw [h₀.1] at l g
  have alt : (F.top p).xi w≤0 := by
    unfold ui at g
    linarith only [g,le_mul_of_one_le_right (zero_le_one.trans F.det.C) h₀.2.2,
      mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans F.det.D) h₀.2.1]
  have e : (F.top p).zi w=1 := by omega
  have h : (F.top p).zi x≤0 := (F.top_coords p x).1.trans_le (sub_nonpos.mpr hz)
  have bound : (F.top p).xi w≤(F.top p).zi w*(c+d-1) := by
    rw [e,one_mul];have := F.det.C;have := F.det.D;omega
  obtain ⟨u,v⟩ := (F.top p).exchange.cut_low_aux A K.2 hv hw e (.inr bound) hx h hn
  have hy := (F.top_good p hv).1
  have hz₀ := h₀.1
  unfold zi at hy hz₀
  obtain ⟨x₁,x₂⟩ := F.cut_inverse w y x (by omega)
  let f := cut (-H) (d • P-c • Q-c • H) y w
  let g := cut (-H) (b • P-a • Q+(1-a) • H) y w
  change g y<g x at u
  change f x<f y at v
  have m : 1≤f y-f x := by omega
  have n : 1≤g x-g y := by omega
  change cut H P w y x-cut H P w y y=a*(f x-f y)-c*(g x-g y) at x₁
  change cut H Q w y x-cut H Q w y y=b*(f x-f y)-d*(g x-g y) at x₂
  constructor
  · linarith only [x₁,le_mul_of_one_le_right (zero_le_one.trans F.det.A) m,
      le_mul_of_one_le_right (zero_le_one.trans F.det.C) n]
  linarith only [x₂,le_mul_of_one_le_right (zero_le_one.trans F.det.B) m,
    le_mul_of_one_le_right (zero_le_one.trans F.det.D) n]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
