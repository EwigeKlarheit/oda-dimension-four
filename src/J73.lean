import J72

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

theorem add_if {s : ℤ} (ht : t=1 ∨ t=2)
    (hi : S.D z i=t+2) (hj : S.D z j=r+s)
    (hr : 1 ≤ r) (hr' : r ≤ b*t) (hs : 1 ≤ s) (hs' : s ≤ 2*b)
    (old : ∀ v : V, ∀ h k, S.Board v i j h k →
      S.edgeAt i j 2 s h (bump S i h 2) → S.freeLine i j t r h →
      ∃ m ≤ 1, S.edgeAt i j t r h m) : Split V z := by
  have N := T.terrace (r:=r) ht (by omega) (by omega)
  have U := T.terrace (t:=2) (r:=s) (.inr rfl) (by omega) (by omega)
  obtain ⟨P,he,h₁,h₂⟩ := N.get_plane
  have C : S.Combo z i j t r 2 s P := ⟨⟨N,he,h₁,h₂⟩,U,hi,hj,T.hd⟩
  exact C.settle T rfl (by omega) (by omega) old

end Twin

end Oda.Concrete.Smooth

