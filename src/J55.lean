import J54

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

theorem summit (f : R4 →ₗ[ℝ] ℝ) :
    ∃ (v : V) (h k : I), S.Board v i j h k ∧
      f (embed (S.step v h)) ≤ 0 ∧ f (embed (S.step v k)) ≤ 0 := by
  classical
  let F := Finset.univ.filter (fun v : V => S.level i v=0 ∧ S.level j v=0)
  have he : F.Nonempty := by
    obtain ⟨v,hi,hj⟩ := T.start
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image F (fun v : V => f (embed v.val)) he
  obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨a,c,N⟩ := T.board hi hj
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

end Twin

end Oda.Concrete.Smooth

