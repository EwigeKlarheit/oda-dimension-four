import J45

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M


def axis (S : Smooth V I) (i j : I) := (S.normal i).ker ⊓ (S.normal j).ker

omit [Fintype I] M in
theorem mem_axis (S : Smooth V I) (i j : I) (d : R4) :
    d ∈ axis S i j ↔ S.normal i d = 0 ∧ S.normal j d = 0 := by rfl

omit [Fintype I] M in
theorem mem_int (S : Smooth V I) (i j : I) (d : L4) :
    embed d ∈ axis S i j ↔ S.row i d = 0 ∧ S.row j d = 0 := by
  simp [mem_axis,normal,extend_at]

omit [Fintype I] in
theorem in_axis : embed (S.step v h) ∈ axis S i j :=
  (mem_int _ _ _ _).mpr ⟨S.coeff_zero M.i0 M.ih,S.coeff_zero M.j0 M.jh⟩

theorem coords {d : R4} (hd : d ∈ axis S i j) :
    d = (-S.normal h d) • embed (S.step v h) + (-S.normal k d) • embed (S.step v k) := by
  have hx := (mem_axis _ _ _ _).mp hd
  have h₁ := (S.level_zero _ _).mp M.h0;have h₂ := (S.level_zero _ _).mp M.k0
  apply sub_eq_zero.mp; apply S.separates v
  intro l hl
  change S.normal l _ = 0
  rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases M.all_rows ((S.level_zero _ _).mpr hl) with rfl|rfl|rfl|rfl
  · rw [S.off_step _ _ _ hl M.ih,S.off_step _ _ _ hl M.ik,hx.1];ring
  · rw [S.off_step _ _ _ hl M.jh,S.off_step _ _ _ hl M.jk,hx.2];ring
  · rw [S.at_step _ _ h₁,S.off_step _ _ _ h₁ M.hk];ring
  rw [S.off_step _ _ _ h₂ M.hk.symm,S.at_step _ _ h₂];ring

theorem eq_axis {d e : R4} (hd : d ∈ axis S i j) (he : e ∈ axis S i j)
    (hh : S.normal h d = S.normal h e) (hk : S.normal k d = S.normal k e) : d=e := by
  exact (M.coords hd).trans (by rw [hh,hk,← M.coords he])

theorem eval {d : R4} (hd : d ∈ axis S i j) (f : R4 →ₗ[ℝ] ℝ) :
    f d = (-S.normal h d) * f (embed (S.step v h)) + (-S.normal k d) * f (embed (S.step v k)) := by
  conv => lhs;rw [M.coords hd]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end Board

end Oda.Concrete.Smooth

