import J44

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

structure Board (S : Smooth V I) (v : V) (i j h k : I) : Prop where
  i0 : S.level i v = 0
  j0 : S.level j v = 0
  h0 : S.level h v = 0
  k0 : S.level k v = 0
  ij : i ≠ j
  ih : i ≠ h
  ik : i ≠ k
  jh : j ≠ h
  jk : j ≠ k
  hk : h ≠ k

namespace Board
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M

omit [Fintype I] in
theorem swap : S.Board v i j k h :=
  ⟨M.i0,M.j0,M.k0,M.h0,M.ij,M.ik,M.ih,M.jk,M.jh,M.hk.symm⟩

omit [Fintype I] in
theorem rotate : S.Board v i h k j :=
  ⟨M.i0,M.h0,M.k0,M.j0,M.ih,M.ik,M.ij,M.hk,M.jh.symm,M.jk.symm⟩

omit [Fintype I] in
theorem switch : S.Board v j i h k :=
  ⟨M.j0,M.i0,M.h0,M.k0,M.ij.symm,M.jh,M.jk,M.ih,M.ik,M.hk⟩

theorem all_rows (hr : S.level l v = 0) : l=i ∨ l=j ∨ l=h ∨ l=k := by
  classical
  have hx : S.activeSet v = {i,j,h,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,S.active_eq,← S.level_zero,M.i0,M.j0,M.h0,M.k0]
    simp [S.active_card,M.ij,M.ih,M.ik,M.jh,M.jk,M.hk]
  have he := (S.active_eq v l).mpr ((S.level_zero _ _).mp hr)
  rwa [hx,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at he

theorem eq (hi : S.sl i x = S.sl i y) (hj : S.sl j x = S.sl j y)
    (hh : S.sl h x = S.sl h y) (hk : S.sl k x = S.sl k y) : x=y := by
  apply S.sl_ext v;intro l hl
  rcases M.all_rows hl with rfl|rfl|rfl|rfl <;> assumption

theorem site (a b c d : ℤ) :
    ∃ x, S.sl i x = a ∧ S.sl j x = b ∧ S.sl h x = c ∧ S.sl k x = d := by
  classical
  let f := fun u => if u=i then a else if u=j then b else if u=h then c else d
  refine ⟨S.chartPoint v f,?_⟩
  rw [S.chartPoint_sl _ _ _ M.i0,S.chartPoint_sl _ _ _ M.j0,S.chartPoint_sl _ _ _ M.h0,
    S.chartPoint_sl _ _ _ M.k0]
  simp [f,M.ij.symm,M.ih.symm,M.ik.symm,M.jh.symm,M.jk.symm,M.hk.symm]

end Board

end Oda.Concrete.Smooth

