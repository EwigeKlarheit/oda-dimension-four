import J88

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Twin
variable (T : S.Twin z i j l 1) (M : S.Board v i j h k)
include T

include M in
theorem inner_unit (hns : ¬Split V z)
    (hn : ¬ ∃ x ∈ S.plank i j 2 0, S.sl h x=bump S i h 2) :
    S.unitAt i j 2 1 h k := by
  obtain ⟨x,hx,h₁,h₂⟩ := T.corner_pair M hn (.inl rfl)
  obtain ⟨y,hy,h₃,h₄⟩ := T.corner_pair M hn (.inr rfl)
  obtain ⟨p,hp,h₅,h₆⟩ := T.outer_unit M hns hn
  have N := T.terrace (r:=1) (t:=2) (.inr rfl) (by omega) (by omega)
  have ha := face_mix (plank_real hp) (plank_real hy) (u:=1/2) (s:=1)
    (by norm_num) (by norm_num) (by norm_num)
  refine N.press_unit M hx h₁ h₂ ha ?_ ?_
  · rw [Row.interpolate,Row.at_int,Row.at_int,bank_int,bank_int]
    unfold sl at h₅ h₃
    rw [h₅,h₃];norm_num
  rw [Row.interpolate,Row.at_int,Row.at_int,bank_int,bank_int]
  unfold sl at h₆ h₄;rw [h₆,h₄];norm_num

theorem four_thin : Split V z := by
  by_contra hns
  have hd := T.thin_depth
  apply hns
  apply T.add_if (t:=2) (r:=1) (s:=2) (.inr rfl) hd.1 hd.2.1 (by omega)
    (by omega) (by omega) (by omega)
  intro v h k M he hf
  by_cases hh : S.edgeAt i j 2 1 h (bump S i h 2)
  · exact ⟨_,(bump_bound _ _).2,hh⟩
  have N := T.terrace (r:=1) (t:=2) (.inr rfl) (by omega) (by omega)
  have hn : ¬ ∃ x ∈ S.plank i j 2 0, S.sl h x=bump S i h 2 :=
    fun ho => hh (N.bracket M he ho (.inl ⟨by omega,by omega⟩))
  have h₁ := (T.corner_min M hn).1
  rw [h₁] at hh
  exact ⟨1,le_rfl,M.chord_one hf hh (fun _ _ Q => T.corner_pair Q hn (.inl rfl))
    (fun _ _ Q => T.inner_unit Q hns hn)⟩

end Twin

end Oda.Concrete.Smooth

