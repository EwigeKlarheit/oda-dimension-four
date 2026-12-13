import J75

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Terrace
variable (N : S.Terrace i j t r)
include N

theorem bracket (M : S.Board v i j h k) {s w : ℤ}
    (hs : S.edgeAt i j t s h (bump S i h t))
    (hw : ∃ x ∈ S.plank i j t w, S.sl h x = bump S i h t)
    (hb : w<r ∧ r≤s ∨ s≤r ∧ r<w) : S.edgeAt i j t r h (bump S i h t) := by
  let d := ((r:ℝ)-w)/(s-w)
  have hd : 0 < d ∧ d ≤ 1 := by
    unfold d
    rcases hb with ⟨a,c⟩|⟨a,c⟩
    · have h : (w:ℝ)<r := by exact_mod_cast a
      have h' : (r:ℝ)≤s := by exact_mod_cast c
      exact ⟨div_pos (by linarith) (by linarith),(div_le_iff₀ (by linarith : 0<(s:ℝ)-w)).mpr (by linarith)⟩
    have h : (s:ℝ)≤r := by exact_mod_cast a
    have h' : (r:ℝ)<w := by exact_mod_cast c
    exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
      (div_le_iff_of_neg (by linarith : (s:ℝ)-w<0)).mpr (by linarith)⟩
  apply N.interpolates M hs hw hd.1 hd.2
  have hn : (s:ℝ)-w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show s≠w by omega))
  have hm : d * ((s:ℝ)-w) = (r:ℝ)-w := div_mul_cancel₀ _ hn
  linarith

omit [Fintype I] in
theorem minimum (M : S.Board v i j h k) :
    ∃ x ∈ S.plank i j t r, S.sl h x = bump S i h t := by
  obtain ⟨x,hx,he,_⟩ := N.rich _ _ _ M
  exact ⟨x,hx,he⟩

end Terrace

end Oda.Concrete.Smooth

