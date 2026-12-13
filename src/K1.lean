import J90

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

def Pos (S : Smooth V I) (i j h k : I) (t s a b : ℤ) :=
  ∃ x, Site V 1 x ∧ S.sl i x=t ∧ S.sl j x=s ∧ S.sl h x=a ∧ S.sl k x=b

namespace Board
variable (M : S.Board v i j h k)
include M

omit [Fintype I] in
theorem roll : S.Board v h k i j :=
  ⟨M.h0,M.k0,M.i0,M.j0,M.hk,M.ih.symm,M.jh.symm,M.ik.symm,M.jk.symm,M.ij⟩

omit [Fintype I] in
theorem diagonal : S.Board v h j i k :=
  ⟨M.h0,M.j0,M.i0,M.k0,M.jh.symm,M.ih.symm,M.hk,M.ij.symm,M.jk,M.ik⟩

theorem row_sl (g : I) (x : L4) :
    S.sl g x = S.level g v + S.speed v (S.row g) i*S.sl i x +
        S.speed v (S.row g) j*S.sl j x + S.speed v (S.row g) h*S.sl h x +
        S.speed v (S.row g) k*S.sl k x := by
  classical
  have he := S.deficit_eq v (S.row g) x
  have hf : S.deficit v (S.row g) x = ∑ r ∈ ({i,j,h,k}:Finset I),
      S.speed v (S.row g) r*S.sl r x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro l _ hl
    have hl' : S.row l v ≠ S.height l := fun e =>
      hl (by simpa only [Finset.mem_insert,Finset.mem_singleton] using
        M.all_rows ((S.level_zero _ _).mpr e))
    simp [speed,step,hl']
  rw [hf] at he
  simp [M.ij,M.ih,M.ik,M.jh,M.jk,M.hk] at he
  unfold sl level at *;linarith

omit [Fintype I] in
theorem at_corner : S.Pos i j h k 0 0 0 0 :=
  ⟨v,one_site.mpr (vertex v),M.i0,M.j0,M.h0,M.k0⟩

theorem unit : S.Pos i j h k 1 0 0 0 :=
  ⟨S.firstSite v i,S.unit_site v i,S.first_main M.i0,S.first_kept M.j0 M.ij.symm,
    S.first_kept M.h0 M.ih.symm,S.first_kept M.k0 M.ik.symm⟩

end Board

end Oda.Concrete.Smooth

