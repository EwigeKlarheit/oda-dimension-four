import K65

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

omit [Fintype I] in
theorem sum_norm (p : R4) : ∑ j∈T, S.normal j p = S.normal i p := by
  have hr : ∑ j∈T, S.row j=S.row i := by
    apply AddMonoidHom.ext;intro d; rw [AddMonoidHom.finsetSum_apply];exact L.zero_sum d
  rw [← LinearMap.sum_apply,show (∑ j∈T, S.normal j)=S.normal i from
    (map_sum extend (fun j=>S.row j) T).symm.trans (congrArg extend hr)]

omit [Fintype I] in
theorem sum_cost (p : R4) : ∑ j∈T, (bank S j).r p = 1+(bank S i).r p := by
  have h := L.sum 0
  simp only [sl,map_zero,sub_zero] at h
  simp only [bank_real,Finset.sum_sub_distrib,L.sum_norm]
  have he : ∑ j∈T, (S.height j:ℝ)=1+S.height i := by exact_mod_cast h
  rw [he];ring

omit [Fintype I] in
theorem floor {p : R4} (hp : ∀ j, j≠i → 0≤(bank S j).r p) : -1≤(bank S i).r p := by
  have hh := Finset.sum_nonneg (s:=T) (f:=fun j => (bank S j).r p)
    (fun j hj => hp _ (by rintro rfl;exact L.omitRow hj))
  rw [L.sum_cost] at hh;linarith

omit L in
theorem support_base (S : Smooth V I) (i : I) (f : R4 →ₗ[ℝ] ℝ) :
    ∃ v : V, S.level i v=0 ∧ ∀ j, j≠i → f (embed (S.step v j)) ≤ 0 := by
  classical
  let W := Finset.univ.filter (fun v : V => S.level i v = 0)
  obtain ⟨u,hu⟩ := S.touches i
  obtain ⟨v,hv,ht⟩ := W.exists_max_image (fun w => f (embed w.val)) ⟨u,by simp [W,S.level_zero,hu]⟩
  have h₁ := (Finset.mem_filter.mp hv).2
  refine ⟨v,h₁,?_⟩
  intro j hn
  by_cases hj : S.row j v = S.height j
  · obtain ⟨w,n,hn',hw⟩ := S.edge_exists v j hj
    have hp := ht w (by simp only [W,Finset.mem_filter,Finset.mem_univ,true_and];exact S.base_edge h₁ hj hn hw)
    rw [hw,map_add,map_zsmul,map_add,map_zsmul,add_le_iff_nonpos_right,zsmul_eq_mul] at hp
    exact nonpos_of_mul_nonpos_right hp (by exact_mod_cast (show (0 : ℤ)<n by omega))
  rw [step,if_neg hj,map_zero,map_zero]

end Collar

end Oda.Concrete.Smooth

