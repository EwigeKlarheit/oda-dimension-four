import K120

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

theorem next_cost (P:S.Pos i j h k 1 1 0 0) :
    (∃ s,S.Pos i j h k 1 s 1 0 ∧ s≤1) ∨ ∃ l b,S.Spring i h l k b := by
  by_cases ha:S.Pos i h j k 1 1 0 0
  · obtain ⟨x,hx,hi,hh,hj,hk⟩ := ha
    exact .inl ⟨0,⟨x,hx,hi,hj,hh,hk⟩,by omega⟩
  obtain ⟨l,c,b,u,w,T⟩ := M.rotate.swap.triangle_of_missing ha
  have hc : 0≤c := by
    obtain ⟨x,hx,hi,hj,hh,hk⟩ := P
    have := T.bound (t:=1) (s:=0) (a:=1) (b:=0) ⟨x,hx,hi,hh,hj,hk⟩
    rw [mul_one,mul_zero] at this;omega
  rcases hc.eq_or_lt with he|he
  · subst c;exact .inr ⟨l,b,T.swap.spring⟩
  obtain ⟨x,hx,hi,hh,hj,hk⟩ := T.one_cost (t:=1) (s:=1) zero_le_one zero_le_one (by omega)
  exact .inl ⟨1,⟨x,hx,hi,hj,hh,hk⟩,le_rfl⟩

theorem sprung (W:S.Spring i h l k b) : ∃ w,S.Board w l j h k := by
  have hv : S.level l v=1 := by
    change S.sl l v.val=1
    rw [W.plane,show S.sl i v.val=0 from M.i0,show S.sl h v.val=0 from M.h0,
      show S.sl k v.val=0 from M.k0];ring
  have hs : S.sl l (S.firstSite v i)=0 := by
    rw [W.plane,S.first_main M.i0,S.first_kept M.h0 M.ih.symm,S.first_kept M.k0 M.ik.symm];ring
  obtain ⟨w,N,_⟩ := M.adjacent hv hs
  exact ⟨w,N⟩

end Board

end Oda.Concrete.Smooth

