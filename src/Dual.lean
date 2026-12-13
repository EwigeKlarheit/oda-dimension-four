import Leverage

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity
variable {ι κ X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}

/-- The threshold property of the chosen test rows. At stage k, every
rank-(k+1) subset contains a row scoring at most cap k. -/
structure Threshold (f : ι → X →ₗ[ℝ] ℝ) (score : ι → ℝ) (cap : Fin n → ℝ) : Prop where
  dim : ∀ T, rowRank f T ≤ n
  witness : ∀ T, ∀ k : Fin n, k.val < rowRank f T → ∃ i ∈ T, score i ≤ cap k

/-- Coordinate scalings need not be invertible. -/
theorem rank_scale_le (f : ι → X →ₗ[ℝ] ℝ) (c : ι → ℝ) (T : Finset ι) :
    rowRank (fun i => c i • f i) T ≤ rowRank f T := by
  let g : (↥T → ℝ) →ₗ[ℝ] (↥T → ℝ) := LinearMap.pi
    (fun i : T => c i.val • (LinearMap.proj i : (↥T → ℝ) →ₗ[ℝ] ℝ))
  have he : restrictRows (fun i => c i • f i) T = g.comp (restrictRows f T) := by
    ext
    rfl
  unfold rowRank
  rw [he, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

variable [Fintype ι]

/-- A single linear family maps a list of witnesses into the unit ball.
This is the only leverage estimate needed for *both* sides of transference. -/
def evalRankData (f : ι → X →ₗ[ℝ] ℝ) (c : ι → ℝ) (x : ι → X)
    {score : ι → ℝ} {cap : Fin n → ℝ} (h : Threshold f score cap)
    (hn : ∀ i, (∑ j, (c j * f j (x i))^2) ≤ 1) :
    RankData (fun i => (c i * f i (x i))^2) score cap where
  rk := rowRank f
  dim := h.dim
  total := by
    intro T
    apply (sublist (fun j => c j • f j) x hn T).trans
    exact_mod_cast rank_scale_le f c T
  threshold := by
    intro T k hk a _ hs
    obtain ⟨i,hi,hi'⟩ := h.witness T k hk
    exact (hs i hi).trans_le hi'

variable [Fintype κ]

/-- Contact identity (11), in quadratic-form coordinates.
Here scale i = R√(b i) / ℓ i; ell₂ denotes the *square* of ℓ.
No conclusion on the size of R is part of the input. -/
structure Contacts (f : ι → X →ₗ[ℝ] ℝ) (v : κ → X →ₗ[ℝ] ℝ) (R : ℝ) where
  a : κ → ℝ
  b : ι → ℝ
  ell₂ : ι → ℝ
  scale : ι → ℝ
  witness : ι → X
  polar : ∀ i j, (v j (witness i))^2 ≤ 1
  positive : ∀ i, 0 < f i (witness i)
  nonneg : ∀ i, 0 ≤ ell₂ i
  apos : ∀ j, 0 ≤ a j
  asum : ∑ j, a j = 1
  bsum : ∑ i, b i = 1
  scale_eq : ∀ i, (scale i)^2 * ell₂ i = R^2 * b i
  contact : ∀ x, (∑ i, (scale i * f i x)^2) = ∑ j, a j * (v j x)^2

namespace Contacts
variable {f : ι → X →ₗ[ℝ] ℝ} {v : κ → X →ₗ[ℝ] ℝ} {R : ℝ} (C : Contacts f v R)
def score (i : ι) := C.ell₂ i / (f i (C.witness i))^2

theorem unit (i : ι) : (∑ j, (C.scale j * f j (C.witness i))^2) ≤ 1 := by
  rw [C.contact]
  apply le_trans _ C.asum.le
  refine Finset.sum_le_sum (fun j _ => ?_)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (C.polar i j) (C.apos j)

theorem diagonal_identity (i : ι) :
    (C.scale i * f i (C.witness i))^2 * C.score i = R^2 * C.b i := by
  rw [score, mul_pow, mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos (C.positive i)).ne',
    C.scale_eq]

/-- Direct derivation of (13) from (11). This bypasses (12); no singular
matrix factorization or invertibility hypothesis enters the proof. -/
theorem dual {cap : Fin n → ℝ} (h : Threshold f C.score cap)
    (hc : ∀ k, 0 ≤ cap k) : R^2 ≤ ∑ k, cap k := by
  have H := (evalRankData f C.scale C.witness h C.unit).budget
    (fun i => div_nonneg (C.nonneg i) (sq_nonneg _)) hc
  simp only [C.diagonal_identity, ← Finset.mul_sum, C.bsum, mul_one] at H
  exact H

end Contacts
end Oda.Parity
