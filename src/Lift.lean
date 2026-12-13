import Dual
import Primal
import Mathlib.Data.Real.Sqrt

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {ι X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Remove a multiple of the distinguished first covector from every
remaining row, without removing the distinguished row itself. -/
def unlift (f : Option ι → X →ₗ[ℝ] ℝ) (y : X) : Option ι → X →ₗ[ℝ] ℝ
  | none => f none
  | some i => f (some i) - (f (some i) y) • f none

/-- On sublists missing the distinguished row this is precomposition
with a projection. On the others it is postcomposition with a shear. -/
theorem rank_unlift (f : Option ι → X →ₗ[ℝ] ℝ) (y : X) (T : Finset (Option ι)) :
    rowRank (unlift f y) T ≤ rowRank f T := by
  classical
  unfold rowRank
  by_cases h : none ∈ T
  · let b : T := ⟨none,h⟩
    let c : Option ι → ℝ := fun j => match j with
      | none => 0
      | some i => f (some i) y
    let g : (↥T → ℝ) →ₗ[ℝ] (↥T → ℝ) := LinearMap.pi
      (fun j : T => (LinearMap.proj j : (↥T → ℝ) →ₗ[ℝ] ℝ) - c j.val • LinearMap.proj b)
    have he : restrictRows (unlift f y) T = g.comp (restrictRows f T) := by
      apply LinearMap.ext
      intro x
      funext j
      change unlift f y j.val x = f j.val x - c j.val * f none x
      cases j.val <;> simp [c, unlift]
    rw [he, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  · apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    refine ⟨x - (f none x) • y, ?_⟩
    funext j
    change f j.val (x - (f none x) • y) = unlift f y j.val x
    rcases j with ⟨j,hj⟩
    cases j with
    | none => exact (h hj).elim
    | some i => simp [unlift, mul_comm]

variable [Fintype ι] {M α : Type*} [AddCommGroup M] {n : ℕ}

namespace Frame
variable (D : Frame M α ι)

/-- Geometric data for the kernel rows. The foot y and each maximizing
unit vector xᵢ are unrelated to the rounded lattice target. -/
structure Tests (f : Option ι → X →ₗ[ℝ] ℝ) where
  y : X
  x : ι → X
  foot : f none y = 1
  kernel : ∀ i, f none (x i) = 0
  unit : ∀ i, (∑ j, D.c j * (f (some j) (x i))^2) ≤ 1
  norm : ∀ i, (f (some i) (x i))^2 = D.k₂ i

variable {f : Option ι → X →ₗ[ℝ] ℝ}

/-- The trace weights on the kernel, plus one unit of perpendicular mass,
obey all sublist inequalities, including dependent sublists of lifts. -/
theorem trace_le (W : D.Tests f) (hpos : ∀ i, 0 ≤ D.c i) (T : Finset (Option ι)) :
    (∑ i ∈ T, D.trace i) ≤ (rowRank f T:ℝ) := by
  let c : Option ι → ℝ
    | none => 1
    | some i => √(D.c i)
  let w : Option ι → X
    | none => W.y
    | some i => W.x i
  let g := unlift f W.y
  have hz (j : ι) : g (some j) (w none) = 0 := by
    simp [g,w,unlift,W.foot]
  have he (i j : ι) : (c (some j) * g (some j) (w (some i)))^2 =
      D.c j * (f (some j) (W.x i))^2 := by
    rw [mul_pow]
    simp [g,c,w,unlift,W.kernel,Real.sq_sqrt (hpos j)]
  have hn (i : Option ι) : (∑ j, (c j * g j (w i))^2) ≤ 1 := by
    rw [Fintype.sum_option]
    cases i with
    | none =>
      simp only [hz,mul_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
      simp [c,g,w,unlift,W.foot]
    | some i =>
      simp_rw [he]
      have hf : g none (w (some i)) = 0 := W.kernel i
      simpa [hf] using W.unit i
  have ht (i : Option ι) : D.trace i = (c i * g i (w i))^2 := by
    cases i with
    | none => simp [trace,c,g,w,unlift,W.foot]
    | some i => rw [he,W.norm]; rfl
  simp_rw [ht]
  refine (sublist (fun i => c i • g i) w hn T).trans ?_
  exact_mod_cast (rank_scale_le g c T).trans (rank_unlift f W.y T)

def liftedData {cap : Fin n → ℝ} (W : D.Tests f)
    (hpos : ∀ i, 0 ≤ D.c i) (h : Threshold f D.score cap) :
    RankData D.trace D.score cap where
  rk := rowRank f
  dim := h.dim
  total := D.trace_le W hpos
  threshold := by
    intro T k hk a _ hs
    obtain ⟨i,hi,hi'⟩ := h.witness T k hk
    exact (hs i hi).trans_le hi'

end Frame
end Oda.Parity
