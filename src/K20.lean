import K19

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

theorem lower_unit (hp : S.Pos i j h k 1 1 0 0)
    (he : S.Pos i j h k 2 1 0 0) :
    ∃ s, S.Pos i j h k 1 s 1 0 ∧ s≤1 := by
  by_cases hl : S.Pos i h j k 1 1 0 0
  · obtain ⟨x,hx,hi,hh,hj,hk⟩ := hl
    exact ⟨0,⟨x,hx,hi,hj,hh,hk⟩,by omega⟩
  obtain ⟨l,c,d',u,w,T⟩ := M.rotate.swap.triangle_of_missing hl
  have hc : 1≤c := by
    obtain ⟨x,hx,hi,hj,hh,hk⟩ := he
    have := T.bound (t:=2) (s:=0) (a:=1) (b:=0) ⟨x,hx,hi,hh,hj,hk⟩
    rw [mul_one,mul_zero] at this;omega
  have hf : S.sl i (S.firstSite u h)=0 := by
    have hv := T.plane (S.firstSite u h)
    rw [S.first_kept T.east.i0 T.east.ij,S.first_main T.east.j0,
      S.first_kept T.east.h0 T.east.jh.symm,S.first_kept T.east.k0 T.east.jk.symm,
      mul_zero,mul_zero] at hv;omega
  have hg : 1≤S.sl i (S.firstSite u j) := by
    have hv := T.plane (S.firstSite u j)
    rw [S.first_kept T.east.i0 T.east.ih,S.first_kept T.east.j0 T.east.jh,
      S.first_main T.east.h0,S.first_kept T.east.k0 T.east.hk.symm,mul_one,mul_zero] at hv
    omega
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := T.east.switch.rotate.swap.vertical T.on_i hf hg
  have h₁ := T.plane x
  rw [hi,hh,hj,hk,mul_zero,mul_one] at h₁
  exact ⟨1,M.along_h hp ⟨x,hx,hi,hj,rfl,hk⟩ (by omega) (by omega),le_rfl⟩

end Board

end Oda.Concrete.Smooth

