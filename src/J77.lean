import J76

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

theorem balanced {s : ℤ} (hi : S.D z i=4) (hj : S.D z j=r+s)
    (hr : 2 ≤ r) (hr' : r < 2*b) (hs : 1 ≤ s) (hs' : s ≤ 2*b) : Split V z := by
  apply T.add_if (t:=2) (.inr rfl) hi hj (by omega) (by omega) hs hs'
  intro v h k M he _
  have N := T.terrace (r:=r) (t:=2) (.inr rfl) (by omega) (by omega)
  refine ⟨bump S i h 2,(bump_bound _ _).2,?_⟩
  by_cases hsr : r≤s
  · have A := T.terrace (r:=1) (t:=2) (.inr rfl) (by omega) (by omega)
    exact N.bracket M he (A.minimum M) (.inl ⟨hr,hsr⟩)
  have A := T.terrace (r:=2*b) (t:=2) (.inr rfl) (by omega) (by omega)
  exact N.bracket M he (A.minimum M) (.inr ⟨by omega,hr'⟩)

theorem four_wide (hi : S.D z i=4) (hb : 2 ≤ b) : Split V z := by
  have hh := T.total
  rw [hi] at hh
  have := T.hd j; have := T.hd l
  let r := max 2 (S.D z j-2*b)
  exact T.balanced (r:=r) (s:=S.D z j-r) hi (by omega) (by omega)
    (by omega) (by omega) (by omega)

end Twin

end Oda.Concrete.Smooth

