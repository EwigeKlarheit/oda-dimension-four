import J81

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

theorem from_first {s : ℤ} (hi : S.D z i=3) (hj : S.D z j=r+s)
    (hr : 1 ≤ r) (hr' : r ≤ b) (hs : 1 ≤ s) (hs' : s ≤ 2*b) : Split V z := by
  apply T.add_if (t:=1) (.inl rfl) hi hj hr (by omega) hs hs'
  intro v h k M _ hf
  by_cases hn : S.edgeAt i j 1 r h 0
  · exact ⟨0,by omega,hn⟩
  exact ⟨1,le_rfl,M.chord_one hf hn (fun _ _ Q => T.first_pair Q (by omega) (by omega))
    (fun _ _ Q => T.first_open Q hr hr' hf hn)⟩

theorem three (hi : S.D z i=3) : Split V z := by
  have hh := T.total;rw [hi] at hh
  have := T.hd j; have := T.hd l
  let r := max 1 (S.D z j-2*b)
  exact T.from_first (r:=r) (s:=S.D z j-r) hi (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem large (hb : 2 ≤ b) : Split V z := by
  have := T.hd i;have := T.lab.small
  rcases (show S.D z i=3 ∨ S.D z i=4 by omega) with hi|hi
  · exact T.three hi
  exact T.four_wide hi hb

end Twin

end Oda.Concrete.Smooth

