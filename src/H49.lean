import H48

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

omit [Fintype I] in
theorem exceptional_cost {p r u v c w : ℤ} (h₁ : r ≤ p) (h₂ : 0 ≤ r)
    (h₃ : 1 ≤ u) (h₄ : 1 ≤ v) (h₅ : c ≤ 2) (h₆ : w ≤ 1)
    (h₇ : -w-c*r+u*p+v*r < 0) (h₈ : ∃ a b : ℤ, a*p+b*r=1) :
    p = 1 ∧ r = 1 ∧ w = 1 ∧ c = 2 := by
  have ht := mul_le_mul_of_nonneg_right h₃ (h₂.trans h₁)
  have hu := mul_le_mul_of_nonneg_right h₄ h₂
  have hv := mul_le_mul_of_nonneg_right h₅ h₂
  rw [one_mul] at ht hu
  have he : p=r := by omega
  obtain ⟨a,b,hab⟩ := h₈
  rw [he,← add_mul] at hab
  have hr : r = 1 := by
    have := Int.le_of_dvd (show (0 : ℤ) < 1 by omega) (show r ∣ 1 from ⟨a+b,by rw [mul_comm,hab]⟩)
    have : r ≠ 0 := by intro h;rw [h,mul_zero] at hab;omega
    omega
  rw [he,hr,mul_one,mul_one,mul_one] at h₇
  omega

theorem exceptional {T : Finset I} {y : L4} (hy : A.Safe h T y)
    {M : (B.pad h).Tip (bank S)} (hi : M.i ∈ T) (hj : M.j ∈ T)
    {k : I} (h₁ : S.normal k (embed M.d) ≤ S.normal k (embed M.e)) (h₂ : S.normal k (embed M.e) ≤ 0)
    (L : Walk M (-1)) (hk : (bank S k).r (L.route.atT (1/2)) = 0)
    (hd : ∃ d : L4, embed d ∈ W.vert U ∧ (bank S k).n d = 1) (hn : (bank S k).s y < 0) :
    (bank S k).n M.d = 1 ∧ (bank S k).n M.e = 1 ∧ (bank S k).s M.x = 1 ∧ L.cost = 2 := by
  obtain ⟨hr,h₀⟩ := row_order h₁ h₂
  obtain ⟨he,hu,hv⟩ := displaced A B h hy hi hj L.base k
  have hw := L.route.start (.inr rfl) L.endpt hk
  rw [he,half_cost B h L hk] at hn
  refine exceptional_cost hr h₀ hu hv L.hi hw (by omega) ?_
  obtain ⟨d,hd,hd'⟩ := hd
  exact ⟨_,_,(slope M hd).symm.trans hd'⟩

end Over

end Oda.Concrete.Smooth.Walls

