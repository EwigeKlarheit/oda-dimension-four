import Coset

/-!
Rank-four metric transference in coordinates adapted to a primitive
shortest odd row. No superbase, lift, contact weights or attained dual
norms are needed as input to this statement.
-/

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

theorem square_add_le (x y a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x^2 ≤ a*u) (hy : y^2 ≤ b*v) :
    (x+y)^2 ≤ (a+b)*(u+v) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (ι := Fin 2) Finset.univ
    (r := ![x,y]) (f := ![a,b]) (g := ![u,v])
    (by intro i _; fin_cases i <;> simp <;> assumption)
    (by intro i _; fin_cases i <;> simp <;> assumption)
    (by intro i _; fin_cases i <;> simp <;> assumption)
  simpa only [Fin.sum_univ_two] using h

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {a b c : M} {G : Metric M}

namespace Realization
variable (A : Realization G X)

/-- x lies in the kernel direction and t is the distinguished integral
coordinate. The foot has ambient coordinates (y,1). s is the squared
length of the shortest odd row; the cost below is the squared primal norm. -/
def cost (y : X) (s : ℝ) (x : X) (t : ℝ) : ℝ :=
  A.form (x - t • y) (x - t • y) + t^2 / s

/-- Every upper bound on the squared dual norm of an odd integral row
must be at least s. Quantification over all real vectors avoids making any
assumption about the existence of a maximizing integral point. -/
def Shortest (z : M) (y : X) (s : ℝ) : Prop :=
  ∀ (f : M →+ ℤ) (q : ℤ), (∃ k : ℤ, f z + q = 2*k+1) →
    ∀ B : ℝ, (∀ x t, (A.ext f x + (q:ℝ)*t)^2 ≤ B * A.cost y s x t) → s ≤ B

theorem norm_upper {y : X} {s : ℝ} (hs : 0 < s)
    (hn : ∀ x, 0 ≤ A.form x x)
    (f : M →+ ℤ) (q : ℤ)
    (p m : ℝ) (hp : 0 < p) (hm : 0 ≤ m)
    (he : ∀ x, p * (A.ext f x)^2 ≤ m * A.form x x) :
    ∀ x t, (A.ext f x + (q:ℝ)*t)^2 ≤
      (m/p + s*(A.ext f y + (q:ℝ))^2) * A.cost y s x t := by
  let l := A.ext f y + (q:ℝ)
  intro x t
  let w := x - t • y
  have h₁ : (A.ext f w)^2 ≤ m/p * A.form w w := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact he w
  have h₂ : (l*t)^2 ≤ (s*l^2)*(t^2/s) := by
    rw [mul_pow,mul_comm s,mul_assoc,mul_div_cancel₀ _ hs.ne']
  have h₃ : A.ext f x + (q:ℝ)*t = A.ext f w + l*t := by
    unfold w l
    rw [map_sub,map_smul,smul_eq_mul]
    ring
  rw [h₃]
  exact square_add_le _ _ _ _ _ _ (div_nonneg hm hp.le)
    (mul_nonneg hs.le (sq_nonneg l)) (hn w) (div_nonneg (sq_nonneg _) hs.le) h₁ h₂

theorem edge_charge {z : M} {y : X} {s : ℝ} (hs : 0 < s) (h : A.Shortest z y s)
    (hn : ∀ x, 0 ≤ A.form x x)
    (f : M →+ ℤ) (q : ℤ) (ho : ∃ k : ℤ, f z + q = 2*k+1)
    (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (he : ∀ x, p * (A.ext f x)^2 ≤ m * A.form x x) :
    s * (p * (1 - (A.ext f y + (q:ℝ))^2)) ≤ m := by
  rcases hp.eq_or_lt with hp | hp
  · simpa [← hp] using hm
  let l := A.ext f y + (q:ℝ)
  have hcost : s ≤ m/p + s*l^2 := by
    apply h f q ho
    exact A.norm_upper hs hn f q p m hp hm he
  have h₄ := mul_le_mul_of_nonneg_right hcost hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h₄
  change s * (p * (1-l^2)) ≤ m
  linarith

/-- The rank-four primal estimate in R9 §8. The body and optimizing
metric are not used here: it holds for every positive s satisfying the
shortest-row condition in a split lattice. -/
theorem transference_four (H : Basis3 a b c) (z : M) (y : X) (s : ℝ)
    (hs : 0 < s) (h : A.Shortest z y s) :
    ∃ w : M, s * A.cost y s (A.e (z + (2:ℤ) • w)) 1 ≤ 4 := by
  obtain ⟨i,j,k,l,hS,hB,hij,hik,hil,hjk,hjl,hkl⟩ := obtuse G H
  let p := weights G i j k l
  have hp : ∀ r, 0 ≤ p r := by
    intro r
    fin_cases r <;> simp [p,weights] <;> assumption
  have hE (x : M) : G.g x x = ∑ r, p r * (edgeRow hB r x:ℝ)^2 := by
    simp only [edge_eq]
    exact Selling.gram G hB hS.sum x
  have hn (x : X) : 0 ≤ A.form x x := by
    rw [A.parseval _ _ hE]
    exact Finset.sum_nonneg (fun r _ => mul_nonneg (hp r) (sq_nonneg _))
  obtain ⟨m,hbudget,hm,hcoord⟩ := A.envelope _ _ hB hp hE
  have bound (r : Fin 6) : s * (p r * (1 - (lambda A hB z y r)^2)) ≤ m r := by
    rw [lambda_eq]
    exact A.edge_charge hs h hn (edgeRow hB r) _ (odd_at A hB z y r)
      (p r) (m r) (hp r) (hm r) (hcoord r)
  obtain ⟨w,hw⟩ := shift_kernel A hB z y p
  refine ⟨w,?_⟩
  rw [cost,one_smul,one_pow,mul_add,mul_div_cancel₀ _ hs.ne',A.parseval _ _ hE]
  have hsum := mul_le_mul_of_nonneg_left hw hs.le
  have htot := (Finset.sum_le_sum (s := Finset.univ) (fun r _ => bound r)).trans hbudget
  rw [← Finset.mul_sum] at htot
  linarith

end Realization
end Oda.Parity.Selling
