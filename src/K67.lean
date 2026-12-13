import K66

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

omit L in
theorem chart_eval (S : Smooth V I) (p : R4) (v : V) (f : R4 →ₗ[ℝ] ℝ) :
    f p - f (embed v.val) = ∑ j, (bank S j).r p * f (embed (S.step v j)) := by
  rw [←map_sub,S.expansion v (p-embed v.val),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : S.row j v = S.height j
  · rw [map_smul,smul_eq_mul,bank_real,map_sub,normal,extend_at,h,neg_sub]
  simp only [step,if_neg h,map_zero,smul_zero,mul_zero]

theorem support_near {p : R4} (f : R4 →ₗ[ℝ] ℝ)
    (hp : ∀ j, j≠i → 0≤(bank S j).r p) (hi : (bank S i).r p ≤ 0) :
    ∃ v : V, f p≤f (embed v.val) ∨ f p≤f (embed (S.warp i v)) := by
  classical
  obtain ⟨v,hv,ht⟩ := support_base S i f
  have hu : f p - f (embed v.val)≤ (bank S i).r p * f (embed (S.step v i)) := by
    rw [chart_eval S p v f,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    apply add_le_of_nonpos_left
    apply Finset.sum_nonpos
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    exact mul_nonpos_of_nonneg_of_nonpos (hp _ hn) (ht _ hn)
  refine ⟨v,?_⟩
  rcases le_total 0 (f (embed (S.step v i))) with ha|ha
  · exact .inl (sub_nonpos.mp (hu.trans (mul_nonpos_of_nonpos_of_nonneg hi ha)))
  right
  rw [warp,map_sub,map_sub]
  linarith only [hu,mul_le_mul_of_nonpos_right (L.floor hp) ha]

end Collar

end Oda.Concrete.Smooth

