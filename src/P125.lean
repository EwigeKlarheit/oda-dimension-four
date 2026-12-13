import P124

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
variable {E : F.Extreme (!β)} (K : F.Oriented z E) {p q l : ℝ} {y : L4}
variable (A : S.Team z i B N T X)
include A F
include K

omit [Fintype I] in
theorem other_pair (hp : 0<p) (hq : 0≤q) (hl : 0≤l)
    (hx : S.LowSite z i (!β) x) (h : p≤F.val p q l x) :
    (F.xi x≤0 ∧ F.Yv x≤0) ∨ (1≤F.xi x ∧ 1≤F.Yv x) := by
  rcases le_or_gt (F.zi x) 0 with lt|lt
  · rcases le_or_gt (F.Yv x) 0 with le|gt
    · exact .inl ⟨F.opposite_low A hx lt (sub_nonpos.mp le),le⟩
    right
    refine ⟨?_,gt⟩
    by_contra! bad
    unfold val at h
    linarith only [hp,h,mul_nonpos_of_nonneg_of_nonpos hp.le
      (Int.cast_nonpos.mpr (show F.xi x≤0 by omega)),
      mul_nonneg hq (Int.cast_nonneg gt.le),
      mul_nonpos_of_nonneg_of_nonpos hl (Int.cast_nonpos.mpr lt)]
  exact (F.go_up K hx lt).imp (fun h=>⟨h.1,h.2.le⟩) (fun h=>⟨h.1,h.2.1⟩)

omit [Fintype I] in
theorem other_above (hx : S.LowSite z i (!β) x) (h : 0<F.xi x) :
    1≤F.Yv x ∧ F.zi x≤1 := by
  rcases le_or_gt (F.zi x) 0 with lt|lt
  · refine ⟨?_,by omega⟩
    by_contra! bad
    exact h.not_ge (F.opposite_low A hx lt (sub_nonpos.mp (show F.Yv x≤0 by omega)))
  rcases F.go_up K hx lt with g|g
  · exact (h.not_ge g.1).elim
  exact ⟨g.2.1,g.2.2.le⟩

end Diagonal
end LastForty

end Oda.Concrete.Smooth
