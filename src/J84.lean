import J83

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

theorem lift_two (ht : S.climb i (fun a => a=j ∨ a=k)) :
    ∃ x ∈ S.plank i j 2 0, S.sl h x ≤ 1 ∧ S.sl k x=0 := by
  obtain ⟨x,hx,hi,hn,he⟩ := second_sample M.i0 ht
  exact ⟨x,⟨hx,hi,he _ M.ij.symm M.j0 (.inl rfl)⟩,(hn _ M.h0 M.ih.symm).1,
    he _ M.ik.symm M.k0 (.inr rfl)⟩

theorem stopped (hn : ¬S.climb i (fun a => a=j ∨ a=k)) :
    ∃ (w : V) (l : I), S.Board w j h k l ∧ S.level i w=1 ∧ S.level l v=1 ∧
      S.speed w (S.row i) l = -1 := by
  obtain ⟨w,n,a,hn',hw,ha,ha',_⟩ := S.climb_edge M.i0
  have hz := (S.level_zero _ _).mp M.i0
  have hi : S.level i w=n := by
    change S.sl i w=n
    rw [hw,S.sl_shift,S.coeff_unit M.i0,show S.sl i v =0 from M.i0]; ring
  have hj := S.base_edge M.j0 hz M.ij hw
  have hh := S.base_edge M.h0 hz M.ih hw
  have hk := S.base_edge M.k0 hz M.ik hw
  have hl : n=1 := by
    by_contra hl
    exact hn ⟨w,one_site.mpr (vertex w),show 2 ≤ S.level i w by omega,by
      rintro c (rfl|rfl);exact hj;exact hk⟩
  rw [hl] at hi ha
  have ne (u : I) (hu : S.level u v = 0) : u≠a := by rintro rfl;omega
  have N : S.Board w j h k a := ⟨hj,hh,hk,ha',M.jh,M.jk,ne _ M.j0,M.hk,
      ne _ M.h0,ne _ M.k0⟩
  refine ⟨w,a,N,hi,ha,?_⟩
  have he := S.step_match (x:=w.val) (y:=v.val) ha' (by
    intro c hc he
    rcases N.all_rows hc with rfl|rfl|rfl|rfl
    · exact M.j0.trans hj.symm
    · exact M.h0.trans hh.symm
    · exact M.k0.trans hk.symm
    contradiction)
  rw [show S.sl a v=1 from ha,show S.sl a w=0 from ha',sub_zero,one_smul] at he
  have h : S.sl i v = 0 := M.i0
  rw [he,S.sl_add,show S.sl i w=1 from hi] at h
  unfold speed;omega
end Board

end Oda.Concrete.Smooth

