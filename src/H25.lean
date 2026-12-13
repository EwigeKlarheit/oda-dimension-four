import H24

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

def pair := ∀ a b : ℝ, ∃ x : R4, W.f x = a ∧ U.f x = b
def vert := W.f.ker ⊓ U.f.ker

theorem on_vert (v : R4) : v ∈ W.vert U ↔ W.f v = 0 ∧ U.f v = 0 := by rfl

theorem space (f : R4 →ₗ[ℝ] ℝ) : ∃ u ∈ W.vert U, u ≠ 0 ∧ f u = 0 := by
  let F : R4 →ₗ[ℝ] R4 := LinearMap.pi ![W.f,U.f,f,0]
  by_contra! h
  have hi : Function.Injective F := by
    intro x y he
    have hl (i) := congrFun he i
    by_contra hn
    apply h (x-y) ((W.on_vert U _).mpr ⟨by rw [map_sub];exact sub_eq_zero.mpr (hl 0),
      by rw [map_sub];exact sub_eq_zero.mpr (hl 1)⟩) (sub_ne_zero.mpr hn)
    rw [map_sub];exact sub_eq_zero.mpr (hl 2)
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi (fun _ => 1)
  exact zero_ne_one (congrFun hw 3)

def four (f g : R4 →ₗ[ℝ] ℝ) :=
  ∀ a b c d : ℝ, ∃ x, W.f x = a ∧ U.f x = b ∧ f x = c ∧ g x = d

theorem wide {f g : R4 →ₗ[ℝ] ℝ} (h : W.pair U)
    {r u : R4} (hr : r ∈ W.vert U) (hu : u ∈ W.vert U)
    (hr' : f r ≠ 0) (hu' : f u = 0) (hu'' : g u ≠ 0) : W.four U f g := by
  intro a b c d
  obtain ⟨x,hx,hx'⟩ := h a b
  let y := x + ((c-f x)/f r) • r
  rw [on_vert] at hr hu
  have hy : W.f y = a ∧ U.f y = b ∧ f y = c := by
    simp [y,hr,hx,hx',div_mul_cancel₀ _ hr']
  refine ⟨y + ((d-g y)/g u) • u,?_⟩
  simp [hy,hu,hu',div_mul_cancel₀ _ hu'']

theorem determine {f g : R4 →ₗ[ℝ] ℝ} (h : W.four U f g) {x y : R4}
    (h₁ : W.f x = W.f y) (h₂ : U.f x = U.f y) (h₃ : f x = f y) (h₄ : g x = g y) : x=y := by
  let F : R4 →ₗ[ℝ] R4 := LinearMap.pi ![W.f,U.f,f,g]
  have hi : Function.Surjective F := by
    intro w
    obtain ⟨z,h₀,h₁',h₂',h₃'⟩ := h (w 0) (w 1) (w 2) (w 3)
    refine ⟨z,?_⟩
    ext i
    fin_cases i <;> first | exact h₀ | exact h₁' | exact h₂' | exact h₃'
  apply LinearMap.injective_iff_surjective.mpr hi
  ext i
  fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄

end Oda.Concrete.Smooth.Walls

