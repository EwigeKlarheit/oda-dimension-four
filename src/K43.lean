import K42

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem axis_cut {p : R4} (hp : S.Faced i j t s p)
    (hx : x ∈ S.plank i j t s) (he : (bank S h).r p < S.sl h x) :
    ∃ y ∈ S.plank i j t s, S.sl h y < S.sl h x := by
  by_contra! hn
  have hu : S.Lowest i j h k t s 1 0 x := by
    refine ⟨hx,fun y hy=>?_⟩
    rw [one_mul,zero_mul,one_mul,zero_mul];have := hn y hy;omega
  have := M.rail_ineq hp (S.scope_one _ _ _ _) (S.scope_zero _ _ _ _)
    (by omega) (by omega) (by omega) hu
  norm_num at this;linarith

omit M in
theorem slope {A B : ℝ} (hx : x ∈ S.plank i j t s)
    (hmin : ∀ y∈S.plank i j t s,
      0≤A*((S.sl h y:ℝ)-S.sl h x)+B*((S.sl k y:ℝ)-S.sl k x))
    (hA : 0≤A) (hB : 0<B)
    (hy : ∃ y ∈ S.plank i j t s, S.sl h y < S.sl h x) :
    ∃ a b, a ∈ S.scope i j t s ∧ b ∈ S.scope i j t s ∧
      0≤a ∧ 0<b ∧ S.Lowest i j h k t s a b x ∧ (b:ℝ)*A≤(a:ℝ)*B := by
  classical
  let F := (S.sites i j t s).filter (fun y => S.sl h y < S.sl h x)
  have hn : F.Nonempty := by
    obtain ⟨y,hy,h'⟩ := hy
    exact ⟨y,Finset.mem_filter.mpr ⟨sites_iff.mpr hy,h'⟩⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image F (fun y =>
    ((S.sl k y:ℝ)-S.sl k x)/((S.sl h x:ℝ)-S.sl h y)) hn
  obtain ⟨hy₀,hy₁⟩ := Finset.mem_filter.mp hy
  have hy' := sites_iff.mp hy₀
  let a := S.sl k y-S.sl k x
  let b := S.sl h x-S.sl h y
  have hb : 0<b := sub_pos.mpr hy₁
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have h₁ : (b:ℝ)*A≤(a:ℝ)*B := by
    unfold a b;push_cast;linarith [hmin y hy']
  have ha : 0≤a := by
    have h₂ := (mul_nonneg hb'.le hA).trans h₁
    exact_mod_cast nonneg_of_mul_nonneg_left h₂ hB
  refine ⟨a,b,scope_diff k hy' hx,scope_diff h hx hy',ha,hb,⟨hx,?_⟩,h₁⟩
  intro u hu
  by_cases h' : S.sl h u < S.sl h x
  · have hn := hm u (Finset.mem_filter.mpr ⟨sites_iff.mpr hu,h'⟩)
    have he := (div_le_div_iff₀ (sub_pos.mpr (show (S.sl h y:ℝ)<S.sl h x by exact_mod_cast hy₁))
      (sub_pos.mpr (show (S.sl h u:ℝ)<S.sl h x by exact_mod_cast h'))).mp hn
    have he' : (S.sl k y-S.sl k x)*(S.sl h x-S.sl h u) ≤
        (S.sl k u-S.sl k x)*(S.sl h x-S.sl h y) := by exact_mod_cast he
    unfold a b;linarith
  have hh : 0≤(S.sl h u:ℝ)-S.sl h x := sub_nonneg.mpr (by exact_mod_cast le_of_not_gt h')
  have hh' := mul_le_mul_of_nonneg_right h₁ hh
  have hu' := mul_nonneg hb'.le (hmin u hu)
  have h₂ : (a:ℝ)*S.sl h x+b*S.sl k x ≤ (a:ℝ)*S.sl h u+b*S.sl k u := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hh',hu']
  exact_mod_cast h₂

end Board

end Oda.Concrete.Smooth

