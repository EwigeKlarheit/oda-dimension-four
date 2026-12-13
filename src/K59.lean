import K58

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem crossing (A : S.Tight z i j h m x) :
    ∃ y∈S.plank i j 1 2, S.D z h-m < S.sl h y := by
  obtain ⟨p,hp,hn,he⟩ := A.check.face
  by_contra! hu
  let R : Row := ⟨S.row h,S.D z h-m-S.height h⟩
  have hs (y) : R.s y=S.D z h-m-S.sl h y := by simp [R,Row.s,sl];ring
  have hr : R.r p=0 := by
    rw [bank_real,normal] at he
    simp only [R,Row.r,Int.cast_sub];push_cast at he;linarith only [he]
  have hl (y) (hy : y ∈ S.plank i j 1 2) : 0≤R.s y := by
    rw [hs];exact sub_nonneg.mpr (hu _ hy)
  obtain ⟨y,hy,h₁,h₂⟩ := M.rail_side ⟨x,A.real⟩ hp hl hr (S.normal k)
  obtain ⟨u,hu,h₃,h₄⟩ := M.rail_side ⟨x,A.real⟩ hp hl hr (-S.normal k)
  rw [hs,sub_eq_zero] at h₁ h₃
  have hoe : y=u := by
    by_contra hah
    exact A.deny ⟨_,le_rfl,y,hy,u,hu,hah,h₁.symm,h₃.symm⟩
  subst u
  have h₅ : S.normal k p=S.normal k (embed y) := h₂.antisymm (neg_le_neg_iff.mp h₄)
  have hk : (bank S k).r p=S.sl k y := by
    rw [bank_real,h₅,normal,extend_at,sl,Int.cast_sub]
  obtain ⟨u,hh⟩ := M.chart_int hp he hk
  exact hn _ hh

theorem reach_min (A : S.Tight z i j h m x) :
    ∃ a b, S.Pos i j h k 2 1 m a ∧ S.Pos i j h k 2 1 m b ∧ a<b := by
  obtain ⟨u,hu,y,hy,hn,hh,hk⟩ := A.check.edge
  have P := pos_of_plank h k hu
  have Q := pos_of_plank h k hy
  rw [hh] at P
  rw [hk] at Q
  rcases lt_trichotomy (S.sl k u) (S.sl k y) with h'|h'|h'
  · exact ⟨_,_,P,Q,h'⟩
  · exact False.elim (hn (M.eq (hu.2.1.trans hy.2.1.symm)
      (hu.2.2.trans hy.2.2.symm) (hh.trans hk.symm) h'))
  exact ⟨_,_,Q,P,h'⟩

end Board

end Oda.Concrete.Smooth

