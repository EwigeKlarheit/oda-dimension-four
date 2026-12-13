import Budget
import Shift
import Mathlib.Data.Fintype.BigOperators

noncomputable section
set_option autoImplicit false
namespace Oda.Parity

/-- The odd integral lift is fixed by its value at the base point. The
half-open interval convention chooses one endpoint in a tie. -/
def oddBase (a b : ℝ) : ℤ := 1 - 2 * ⌊a-b+1⌋

def liftValue (a b : ℝ) : ℝ := (oddBase a b:ℝ) + 2 * (a-b)

theorem oddBase_odd (a b : ℝ) : ∃ k : ℤ, oddBase a b = 2*k + 1 := by
  refine ⟨-⌊a-b+1⌋, ?_⟩
  unfold oddBase
  ring

theorem liftValue_bound (a b : ℝ) : -1 ≤ liftValue a b ∧ liftValue a b ≤ 1 := by
  unfold liftValue oddBase
  push_cast
  constructor <;> linarith [Int.floor_le (a-b+1), Int.lt_floor_add_one (a-b+1)]

/-- g² = k² + λ²s². The direction of the inequality uses that the lift
is *at least* as long as a shortest odd covector. -/
theorem variance_le (s₂ k₂ h l : ℝ) (hh : 0 < h)
    (hs : s₂ ≤ k₂ + l^2*s₂) (hhg : h ≤ k₂ + l^2*s₂)
    (hl : -1 ≤ l ∧ l ≤ 1) :
    1 - l^2 ≤ k₂ * (1/h) := by
  have hv : 0 ≤ 1 - l^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl.2) (show 0 ≤ 1+l by linarith [hl.1])]
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ hh).mpr
  linarith [mul_le_mul_of_nonneg_left hhg hv, mul_le_mul_of_nonneg_left hs (sq_nonneg l)]

variable {ι α M : Type*} [Fintype ι] [Fintype α] [AddCommGroup M] {n : ℕ}

/-- Data for the rank-four step. α labels the (four) kernel superbase nodes
and ι their edges, but the proof is dimension independent once this frame
exists. The metric expansion is a separate hypothesis on the kernel, not a
hypothesis about the value or existence of a suitable shift. -/
structure Frame (M α ι : Type*) [AddCommGroup M] where
  w : M
  b : α → M
  θ : α → ℝ
  src : ι → α
  dst : ι → α
  s₂ : ℝ
  k₂ : ι → ℝ
  c : ι → ℝ
  height : Option ι → ℝ

namespace Frame
variable (D : Frame M α ι)

def a (i : ι) := D.θ (D.src i)
def d (i : ι) := D.θ (D.dst i)
def lam (i : ι) := liftValue (D.a i) (D.d i)
def q (i : ι) := oddBase (D.a i) (D.d i)
def trace : Option ι → ℝ
  | none => 1
  | some i => D.c i * D.k₂ i
def score (i : Option ι) := 1/D.height i
def coeff (x : ℝ) (j : α) : ℤ := ⌊D.θ j+x⌋
def offset (m : α → ℤ) := D.w + ∑ j, m j • D.b j
def representative (z : M) (m : α → ℤ) := z + (2:ℤ) • D.offset m
def deviation (m : α → ℤ) (i : ι) : ℝ :=
  2 * (((m (D.src i):ℝ) - D.a i) - ((m (D.dst i):ℝ) - D.d i))

structure Metric (z : M) (cost : M → ℝ) : Prop where
  positive : ∀ i, 0 < D.height i
  nonnegative : ∀ i, 0 ≤ D.c i
  foot : D.height none ≤ D.s₂
  shortest : ∀ i, D.s₂ ≤ D.k₂ i + (D.lam i)^2 * D.s₂
  dominates : ∀ i, D.height (some i) ≤ D.k₂ i + (D.lam i)^2 * D.s₂
  pythagoras : ∀ m, cost (D.representative z m) =
    1/D.s₂ + ∑ i, D.c i * (D.deviation m i)^2

omit [Fintype ι] [Fintype α] in
theorem deviation_eq (x : ℝ) (i : ι) :
    D.deviation (D.coeff x) i = edge (D.q i) (D.a i) (D.d i) x - D.lam i := by
  unfold deviation coeff edge rounded lam liftValue q a d
  ring

theorem primal {z : M} {cost : M → ℝ} {cap : Fin n → ℝ}
    (metric : D.Metric z cost) (rk : RankData D.trace D.score cap)
    (hc : ∀ k, 0 ≤ cap k) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ cost (D.representative z (D.coeff x)) ≤ ∑ k, cap k := by
  have hb : (∑ i, D.trace i * D.score i) ≤ ∑ k, cap k :=
    rk.budget (fun i => div_nonneg zero_le_one (metric.positive i).le) hc
  rw [Fintype.sum_option] at hb
  obtain ⟨x,hx,hx',hcost⟩ := shift_exists D.q D.a D.d D.lam D.c
    (fun i => oddBase_odd _ _) (fun _ => rfl) (fun i => liftValue_bound _ _)
  refine ⟨x,hx,hx',?_⟩
  rw [metric.pythagoras]
  simp_rw [D.deviation_eq]
  apply le_trans _ hb
  apply add_le_add
  · change 1 / D.s₂ ≤ 1 * (1 / D.height none)
    rw [one_mul]
    exact one_div_le_one_div_of_le (metric.positive none) metric.foot
  · refine hcost.trans (Finset.sum_le_sum ?_)
    intro i _
    change D.c i * (1 - (D.lam i)^2) ≤ D.c i * D.k₂ i * (1 / D.height (some i))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (variance_le _ _ _ _ (metric.positive (some i)) (metric.shortest i)
        (metric.dominates i) (liftValue_bound _ _)) (metric.nonnegative i)

end Frame
end Oda.Parity
