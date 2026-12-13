import H31

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

variable [Fintype I]

theorem flat_unit {R : S.Ridge} (hR : W.frame U R) (k : I)
    (hk : S.row k R.v = S.height k)
    (m : L4) (h₀ : embed m ∈ W.vert U) (h₁ : S.row R.a m = -1) (h₂ : S.row R.b m = 0) :
    -1 ≤ S.row k m ∧ S.row k m ≤ 1 := by
  by_cases hi : k=R.a
  · rw [hi,h₁];omega
  have hn : R.b ≠ R.a := by intro h;rw [h,h₁] at h₂;omega
  have h : W.p m = 0 ∧ U.p m = 0 := by simpa [on_vert,at_vec] using h₀
  have hs := W.small_unit U hR k hk (m-S.step R.v R.a)
    (by rw [map_sub,int_at S R.ha,h₁,sub_self])
    (by rw [map_sub,int_off S R.hb hn,h₂,sub_self]) (by
      intro i
      rw [map_sub,map_sub,h.1,h.2,zero_sub,zero_sub,neg_mul,mul_neg]
      have := W.det U R.v R.a i
      omega)
  rw [map_sub,int_off S hk hi,sub_zero] at hs
  exact hs

theorem across_unit {R : S.Ridge} (hR : W.frame U R) (k : I)
    (hk : S.row k R.v = S.height k)
    (m : L4) (h₁ : S.row R.a m = 0) (h₂ : S.row R.b m = 0)
    (h₃ : W.p m = 1 ∧ U.p m = 0 ∨ W.p m = 0 ∧ U.p m = 1) :
    -1 ≤ S.row k m ∧ S.row k m ≤ 1 := by
  refine W.small_unit U hR k hk m h₁ h₂ ?_
  intro i
  rcases h₃ with h|h
  · simpa only [h,one_mul,mul_zero,sub_zero] using U.step_small R.v i
  rw [h.1,h.2,zero_mul,mul_one];have := W.step_small R.v i;omega

theorem rise_bound {R : S.Ridge} (hR : W.frame U R) (k : I)
    (hk : S.row k R.v = S.height k)
    (m : L4) (h₁ : S.row R.a m = 0) (h₂ : S.row R.b m = 0)
    (h₃ : W.p m = 1) (h₄ : U.p m = 1) :
    -2 ≤ S.row k m ∧ S.row k m ≤ 2 := by
  obtain ⟨x,hx,hx',ha,hb⟩ := W.grid U hR 1 0 0 0
  have := W.across_unit U hR k hk x ha hb (.inl ⟨hx,hx'⟩)
  have h := W.across_unit U hR k hk (m-x)
    (by rw [map_sub,h₁,ha,sub_self]) (by rw [map_sub,h₂,hb,sub_self])
    (.inr ⟨by rw [map_sub,h₃,hx,sub_self],by rw [map_sub,h₄,hx',sub_zero]⟩)
  rw [map_sub] at h;omega

end Oda.Concrete.Smooth.Walls

