import K68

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

theorem new_chart (R : S.Fresh i T) {u : L4} (hu : u ∈ S.spread i) (f : I → ℤ) :
    ∃ y, ∀ j, j≠i → S.sl j u=0 → S.sl j y=f j := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
  by_cases hi : S.level i v=0
  · obtain ⟨x,hx,hx₁,hx₂⟩ := L.realize hi ((∑ j∈T, f j)-1) f (by omega)
    refine ⟨x,fun j hj h => ?_⟩
    by_cases ha : j∈T
    · exact hx₁ _ ha
    exact hx₂ _ (((L.fresh R v hj).2 h).resolve_right ha) hj ha
  refine ⟨S.chartPoint v f,fun j _ h => S.chartPoint_sl v f _ ?_⟩
  rw [warp_eq hi] at h
  exact h

theorem new_edges (R : S.Fresh i T) (u : ↥(S.spread i)) (g:I) :
    ∃ d, ∀ j, j≠i → S.row j u = S.height j →
      (j=g → S.row j d= -1) ∧ (j≠g → S.row j d=0) := by
  classical
  obtain ⟨y,hy⟩ := L.new_chart R u.property (fun j => if j=g then 1 else 0)
  refine ⟨y-u.val,fun j hj h => ?_⟩
  have hy' := hy j hj (by rw [sl,h,sub_self])
  rw [map_sub,h]
  unfold sl at hy'
  constructor
  · intro ha;rw [if_pos ha] at hy';omega
  intro ha;rw [if_neg ha] at hy';omega

omit [Fintype I] in
theorem new_zero (u : ↥(S.spread i)) (p:R4)
    (ht : ∀ j, j≠i → S.row j u = S.height j → S.normal j p = 0) : p=0 := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
  apply S.separates v;intro j hj
  have hj' := (S.level_zero _ _).mpr hj
  by_cases he : j=i
  · subst j
    change S.normal i p=0
    rw [← L.sum_norm]
    apply Finset.sum_eq_zero
    intro k hk
    exact ht _ (by rintro rfl;exact L.omitRow hk) (sub_eq_zero.mp (L.warp_all hj' hk)).symm
  exact ht _ he (sub_eq_zero.mp (warp_hold hj' he)).symm

end Collar

end Oda.Concrete.Smooth

