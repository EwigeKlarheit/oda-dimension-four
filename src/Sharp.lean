import Four
import Mathlib.LinearAlgebra.Prod

/-! Sharp budget transference for an adapted rank-four lattice, with
all rank sublist estimates and the common rounding shift constructed. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

/-- A pointwise domination criterion for a full set of rank budgets.
Only expensive rows in the sublist are retained by the rank bound. -/
theorem local_budget {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    (g : ι → X →ₗ[ℝ] ℝ) (w : ι → ℝ)
    (h : ∀ i, ∀ m : ℝ, 0 ≤ m →
      (∀ x, (g i x)^2 ≤ m * ∑ j, (g j x)^2) → w i ≤ m)
    (T : Finset ι) : (∑ i ∈ T, w i) ≤ (rowRank g T:ℝ) := by
  let W := LinearMap.range (restrictRows g T)
  obtain ⟨m,hm,henv⟩ := Oda.Parity.envelope W
  rw [← Finset.sum_coe_sort]
  refine (Finset.sum_le_sum ?_).trans hm
  intro i _
  have hn : 0 ≤ m i := by simpa [energy] using henv 0 W.zero_mem i
  apply h i.val (m i) hn
  intro x
  have hi := envelope_square henv _ (LinearMap.mem_range_self (restrictRows g T) x) i
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ hn
  change (∑ j : T, (g j.val x)^2) ≤ _
  rw [Finset.sum_coe_sort T (fun j => (g j x)^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ => sq_nonneg _)

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {a b c : M} {G : Metric M}
namespace Realization
variable (A : Realization G X)

abbrev Cov (X : Type*) [AddCommGroup X] [Module ℝ X] := (X × ℝ) →ₗ[ℝ] ℝ

def row4 (f : M →+ ℤ) (q : ℤ) : Cov X :=
  (A.ext f).comp (LinearMap.fst ℝ X ℝ) + (q:ℝ) • LinearMap.snd ℝ X ℝ

theorem row4_eval (f : M →+ ℤ) (q : ℤ) (x : X) (t : ℝ) :
    A.row4 f q (x,t) = A.ext f x + (q:ℝ)*t := rfl

def isOdd (z : M) (v : Cov X) : Prop :=
  ∃ (f : M →+ ℤ) (q : ℤ), (∃ k : ℤ, f z + q = 2*k+1) ∧ v = A.row4 f q

/-- The part of the optimized metric used by the primal argument.
support is the desired lower bound for squared dual lengths. -/
structure Heights (z : M) (y : X) (s : ℝ) (support : Cov X → ℝ) (cap : Fin 4 → ℝ) : Prop where
  positive : ∀ v, A.isOdd z v → 0 < support v
  lower : ∀ v, A.isOdd z v → ∀ B : ℝ,
    (∀ x t, (v (x,t))^2 ≤ B * A.cost y s x t) → support v ≤ B
  profile : ∀ f : Option (Fin 6) → Cov X, (∀ i, A.isOdd z (f i)) →
    Threshold f (fun i => 1 / support (f i)) cap

variable (H : Basis3 a b c) (z : M) (y : X)

def rows : Option (Fin 6) → Cov X
  | none => A.row4 0 1
  | some i => A.row4 (edgeRow H i) (liftInt A H z y i)

theorem rows_odd (i : Option (Fin 6)) : A.isOdd z (A.rows H z y i) := by
  cases i with
  | none => exact ⟨0,1,⟨0,by simp⟩,rfl⟩
  | some i => exact ⟨_,_,odd_at A H z y i,rfl⟩

theorem height_foot {s : ℝ} {support : Cov X → ℝ} {cap : Fin 4 → ℝ}
    (h : A.Heights z y s support cap) (hs : 0 < s) (hn : ∀ x, 0 ≤ A.form x x) :
    support (A.rows H z y none) ≤ s := by
  apply h.lower _ (A.rows_odd H z y none)
  intro x t
  simp only [rows,row4_eval,map_zero,LinearMap.zero_apply,Int.cast_one,one_mul,zero_add,
    cost,mul_add,mul_div_cancel₀ _ hs.ne']
  exact le_add_of_nonneg_left (mul_nonneg hs.le (hn _))

theorem charge {s : ℝ} {support : Cov X → ℝ} {cap : Fin 4 → ℝ}
    (h : A.Heights z y s support cap) (hs : 0 < s) (hn : ∀ x, 0 ≤ A.form x x)
    (ho : A.Shortest z y s) (i : Fin 6) (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (he : ∀ x, p * (A.ext (edgeRow H i) x)^2 ≤ m * A.form x x) :
    support (A.rows H z y (some i)) * (p * (1 - (lambda A H z y i)^2)) ≤ m := by
  rcases hp.eq_or_lt with hp | hp
  · simpa [← hp] using hm
  let B := m/p + s*(lambda A H z y i)^2
  have hu : ∀ x t, (A.rows H z y (some i) (x,t))^2 ≤ B * A.cost y s x t := by
    unfold B
    rw [lambda_eq]
    exact A.norm_upper hs hn (edgeRow H i) (liftInt A H z y i) p m hp hm he
  have h₁ := h.lower _ (A.rows_odd H z y (some i)) B hu
  have h₂ := ho _ _ (odd_at A H z y i) B hu
  have hl : -1 ≤ lambda A H z y i ∧ lambda A H z y i ≤ 1 := liftValue_bound _ _
  have hpos : 0 ≤ 1 - (lambda A H z y i)^2 := by
    nlinarith [hl.1,hl.2]
  have had : support (A.rows H z y (some i)) * (1-(lambda A H z y i)^2) ≤ m/p := by
    apply (mul_le_mul_of_nonneg_right h₁ hpos).trans
    have hu' := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (lambda A H z y i))
    unfold B at *
    linarith
  rw [mul_comm p,← mul_assoc]
  exact (le_div_iff₀ hp).mp had

variable (p : Fin 6 → ℝ)

def root : Option (Fin 6) → ℝ
  | none => 1
  | some i => √(p i)

def scaled (i : Option (Fin 6)) : Cov X :=
  root p i • unlift (A.rows H z y) (y,1) i

theorem scaled_foot (x : X) (t : ℝ) :
    A.scaled H z y p none (x,t) = t := by
  simp [scaled,root,unlift,rows,row4_eval]

theorem scaled_edge (x : X) (t : ℝ) (i : Fin 6) :
    A.scaled H z y p (some i) (x,t) =
      √(p i) * A.ext (edgeRow H i) (x - t • y) := by
  simp [scaled,root,unlift,rows,row4_eval]
  left; ring

theorem scaled_energy (hp : ∀ i, 0 ≤ p i)
    (hE : ∀ x, G.g x x = ∑ i, p i * (edgeRow H i x:ℝ)^2) (x : X) (t : ℝ) :
    (∑ i, (A.scaled H z y p i (x,t))^2) = t^2 + A.form (x-t • y) (x-t • y) := by
  rw [Fintype.sum_option,scaled_foot,A.parseval _ _ hE]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_edge,mul_pow,Real.sq_sqrt (hp i)]

def chargeMass (s : ℝ) (support : Cov X → ℝ) : Option (Fin 6) → ℝ
  | none => support (A.rows H z y none) * (1/s)
  | some i => support (A.rows H z y (some i)) * (p i * (1-(lambda A H z y i)^2))

theorem budget {s : ℝ} {support : Cov X → ℝ} {cap : Fin 4 → ℝ}
    (h : A.Heights z y s support cap) (hs : 0 < s)
    (ho : A.Shortest z y s) (hp : ∀ i, 0 ≤ p i)
    (hE : ∀ x, G.g x x = ∑ i, p i * (edgeRow H i x:ℝ)^2)
    (T : Finset (Option (Fin 6))) :
    (∑ i ∈ T, A.chargeMass H z y p s support i) ≤ (rowRank (A.rows H z y) T:ℝ) := by
  have hn (x : X) : 0 ≤ A.form x x := by
    rw [A.parseval _ _ hE]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  refine (local_budget (A.scaled H z y p) _ ?_ T).trans ?_
  · intro i m hm he
    cases i with
    | none =>
      have hm' : 1 ≤ m := by
        have ht := he (y,1)
        rw [scaled_foot,scaled_energy A H z y p hp hE] at ht
        simpa using ht
      rw [chargeMass,← mul_div_assoc,mul_one]
      exact (div_le_one_of_le₀ (A.height_foot H z y h hs hn) hs.le).trans hm'
    | some i =>
      apply A.charge H z y h hs hn ho i (p i) m (hp i) hm
      intro x
      have ht := he (x,0)
      rw [scaled_edge,scaled_energy A H z y p hp hE,mul_pow,Real.sq_sqrt (hp i)] at ht
      simpa using ht
  · exact_mod_cast (rank_scale_le (unlift (A.rows H z y) (y,1)) (root p) T).trans
      (rank_unlift (A.rows H z y) (y,1) T)

/-- Sharp rank-four primal budget, without a supplied reduced frame. -/
theorem sharp {s : ℝ} {support : Cov X → ℝ} {cap : Fin 4 → ℝ}
    (h : A.Heights z y s support cap) (hs : 0 < s)
    (ho : A.Shortest z y s) (hcap : ∀ i, 0 ≤ cap i)
    (hb : Basis3 a b c) :
    ∃ w : M, A.cost y s (A.e (z + (2:ℤ) • w)) 1 ≤ ∑ k, cap k := by
  obtain ⟨i,j,k,l,hS,hB,hij,hik,hil,hjk,hjl,hkl⟩ := obtuse G hb
  let c := weights G i j k l
  have hp : ∀ r, 0 ≤ c r := by
    intro r
    fin_cases r <;> simp [c,weights] <;> assumption
  have hE (x : M) : G.g x x = ∑ r, c r * (edgeRow hB r x:ℝ)^2 := by
    simp only [edge_eq]
    exact Selling.gram G hB hS.sum x
  let u := A.rows hB z y
  let m := A.chargeMass hB z y c s support
  let score (r : Option (Fin 6)) := 1/support (u r)
  have hpos (r) : 0 < support (u r) := h.positive _ (A.rows_odd hB z y r)
  have hprof : Threshold u score cap := h.profile _ (A.rows_odd hB z y)
  let D : RankData m score cap := {
    rk := rowRank u
    dim := hprof.dim
    total := A.budget hB z y c h hs ho hp hE
    threshold := by
      intro T t ht b _ hh
      obtain ⟨r,hr,hr'⟩ := hprof.witness T t ht
      exact (hh r hr).trans_le hr'
  }
  have ht := D.budget (fun r => div_nonneg zero_le_one (hpos r).le) hcap
  have hfoot : m none * score none = 1/s := by
    change (support (u none) * (1/s)) * (1/support (u none)) = _
    rw [mul_right_comm,mul_div_cancel₀ _ (hpos none).ne',one_mul]
  have hedge (r : Fin 6) : m (some r) * score (some r) = c r * (1-(lambda A hB z y r)^2) := by
    change (support (u (some r)) * (c r * (1-(lambda A hB z y r)^2))) *
      (1/support (u (some r))) = _
    rw [mul_right_comm,mul_div_cancel₀ _ (hpos (some r)).ne',one_mul]
  rw [Fintype.sum_option,hfoot] at ht
  simp_rw [hedge] at ht
  obtain ⟨w,hw⟩ := shift_kernel A hB z y c
  refine ⟨w,?_⟩
  rw [cost,one_smul,one_pow,A.parseval _ _ hE,add_comm]
  exact (add_le_add le_rfl hw).trans ht

end Realization
end Oda.Parity.Selling
