import H49

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem equality_case {x : L4} (Q : W.Track U x (-1))
    {k : I} {α β : ℤ} {t : ℝ} (hq : Q.atT t ∈ hull V) (hk : (bank S k).r (Q.atT t) = 0)
    (hv : ∀ d : L4, embed d ∈ W.vert U →
      (bank S k).n d = α * (bank S Q.i).n d + β * (bank S Q.j).n d)
    (hc : (bank S k).n Q.m = -2) (d : L4) :
    (bank S k).n d = α * (bank S Q.i).n d + β * (bank S Q.j).n d + W.p d + U.p d := by
  obtain ⟨v,hv'⟩ := common S hq
  let R : S.Ridge := ⟨v,Q.i,Q.j,hv' _ (Q.rows t).1,hv' _ (Q.rows t).2⟩
  obtain ⟨a,ha,ha',hu,hu'⟩ := W.grid U (R:=R) Q.independent 1 0 0 0
  let b := -Q.m - a
  have hb : W.p b = 0 := by rw [show b = -Q.m - a from rfl,map_sub,map_neg,Q.wi,ha];norm_num
  have hb' : U.p b = 1 := by rw [show b = -Q.m - a from rfl,map_sub,map_neg,Q.uj,ha'];norm_num
  have hu₁ : S.row R.a Q.m = 0 := neg_eq_zero.mp Q.i0
  have hu₂ : S.row R.b Q.m = 0 := neg_eq_zero.mp Q.j0
  have hv₁ : S.row R.a b = 0 := by simp [b,hu₁,hu]
  have hv₂ : S.row R.b b = 0 := by simp [b,hu₂,hu']
  have h₁ := W.across_unit U (R:=R) Q.independent k (hv' _ hk) a hu hu' (.inl ⟨ha,ha'⟩)
  have h₂ := W.across_unit U (R:=R) Q.independent k (hv' _ hk) b hv₁ hv₂ (.inr ⟨hb,hb'⟩)
  have h₀ : (bank S k).n b = 2 - (bank S k).n a := by
    rw [show b = -Q.m-a from rfl,map_sub,map_neg,hc,neg_neg]
  have hek : (bank S k).n a = 1 ∧ (bank S k).n b = 1 := by
    change -S.row k b = 2 - -S.row k a at h₀
    change -S.row k a = 1 ∧ -S.row k b = 1
    omega
  have hia : (bank S Q.i).n a = 0 := neg_eq_zero.mpr hu
  have hja : (bank S Q.j).n a = 0 := neg_eq_zero.mpr hu'
  have hib : (bank S Q.i).n b = 0 := neg_eq_zero.mpr hv₁
  have hjb : (bank S Q.j).n b = 0 := neg_eq_zero.mpr hv₂
  have he := hv (d-W.p d • a-U.p d • b) (by
    rw [on_vert,at_vec,at_vec]
    simp only [map_sub,map_zsmul,ha,ha',hb,hb',smul_zero];simp)
  simp only [map_sub,map_zsmul,hia,hja,hib,hjb,hek.1,hek.2,smul_zero,sub_zero] at he
  simp only [zsmul_eq_mul,Int.cast_id,mul_one] at he
  omega

end Over

end Oda.Concrete.Smooth.Walls

