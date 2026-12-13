import K38

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem board_of (hne : i≠j) (hi : S.level i v=0) (hj : S.level j v=0) :
    ∃ h k, S.Board v i j h k := by
  classical
  have ha := (S.active_eq v i).mpr ((S.level_zero _ _).mp hi)
  have hb := (S.active_eq v j).mpr ((S.level_zero _ _).mp hj)
  have hc : ((S.activeSet v).erase i |>.erase j).card=2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hb⟩),
      Finset.card_erase_of_mem ha,S.active_card]
  obtain ⟨h,k,hk,he⟩ := Finset.card_eq_two.mp hc
  have ha' : h ∈ ((S.activeSet v).erase i).erase j := by simp [he]
  have hb' : k ∈ ((S.activeSet v).erase i).erase j := by simp [he]
  simp only [Finset.mem_erase,S.active_eq,← S.level_zero] at ha' hb'
  exact ⟨h,k,hi,hj,ha'.2.2,hb'.2.2,hne,ha'.2.1.symm,hb'.2.1.symm,ha'.1.symm,hb'.1.symm,hk⟩
namespace Board
variable (M : S.Board v i j h k)
include M

theorem summit (f : R4 →ₗ[ℝ] ℝ) :
    ∃ (v : V) (h k : I), S.Board v i j h k ∧
      f (embed (S.step v h)) ≤ 0 ∧ f (embed (S.step v k)) ≤ 0 := by
  classical
  let F := Finset.univ.filter (fun v : V => S.level i v=0 ∧ S.level j v=0)
  have he : F.Nonempty := by
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,M.i0,M.j0⟩⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image F (fun v : V => f (embed v.val)) he
  obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨a,c,N⟩ := board_of M.ij hi hj
  have down (d : I) (hd : S.level d v = 0) (hi' : i≠d) (hj' : j≠d) :
      f (embed (S.step v d)) ≤ 0 := by
    have hu := (S.level_zero _ _).mp hd
    obtain ⟨w,n,hn,hw⟩ := S.edge_exists v d hu
    have h := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      S.base_edge hi hu hi'.symm hw,S.base_edge hj hu hj'.symm hw⟩)
    rw [hw,map_add,map_zsmul,map_add,map_zsmul,add_le_iff_nonpos_right] at h
    rw [zsmul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h (by exact_mod_cast (show (0 : ℤ)<n by omega))
  exact ⟨v,a,c,N,down _ N.h0 N.ih N.jh,down _ N.k0 N.ik N.jk⟩

end Board

end Oda.Concrete.Smooth

