import Budget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Each coordinate may be tested at its own witness of norm at most one.
The sum of the squared outcomes is at most the dimension of a common
containing subspace. We prove this without singular values or an invertible
Gram matrix, by maximizing twice a coordinate minus the squared norm.
-/

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {ι : Type*} [Fintype ι]

def energy (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

def dot (u : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * u i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

theorem energy_pos {u : ι → ℝ} (hu : u ≠ 0) : 0 < energy u := by
  have e : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨i,hi⟩ := e
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem dot_self (u : ι → ℝ) : dot u u = energy u := by
  simp [dot, energy, sq]

theorem energy_add (w u : ι → ℝ) (t : ℝ) (h : dot u w = 0) :
    energy (w + t • u) = energy w + t^2 * energy u := by
  calc
    _ = energy w + t^2 * energy u + 2*t * dot u w := by
      change (∑ i, (w i + t * u i)^2) = (∑ i, (w i)^2) +
        t^2 * (∑ i, (u i)^2) + 2*t * (∑ i, w i * u i)
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [h]

theorem energy_smul (w : ι → ℝ) (t : ℝ) : energy (t • w) = t^2 * energy w := by
  simp [energy, Finset.mul_sum, mul_pow]

/-- A diagonal upper envelope, including the case of singular row space. -/
theorem envelope (W : Submodule ℝ (ι → ℝ)) :
    ∃ m : ι → ℝ, (∑ i, m i) ≤ (finrank ℝ W:ℝ) ∧
      ∀ w ∈ W, ∀ i, 2 * w i ≤ m i + energy w := by
  classical
  suffices H : ∀ d : ℕ, ∀ V : Submodule ℝ (ι → ℝ), finrank ℝ V = d →
      ∃ m : ι → ℝ, (∑ i, m i) ≤ (d:ℝ) ∧
        ∀ w ∈ V, ∀ i, 2 * w i ≤ m i + energy w from H _ W rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V hd
    by_cases e : V = ⊥
    · refine ⟨fun _ => 0, by simp, ?_⟩
      intro w hw i
      have hw' : w = 0 := by simpa [e] using hw
      simp [hw', energy]
    obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
    have hn := energy_pos hu'
    let U := V ⊓ LinearMap.ker (dot u)
    have hU : U < V := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro he
      have hzero := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (he hu)).2
      exact hn.ne' (by rw [← dot_self]; exact hzero)
    have hdim : finrank ℝ U < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hU
    obtain ⟨m,hm,hcoord⟩ := ih _ hdim U rfl
    refine ⟨fun i => m i + (u i)^2 * (energy u)⁻¹,?_,?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      change (∑ i, m i) + energy u * (energy u)⁻¹ ≤ _
      rw [mul_inv_cancel₀ hn.ne']
      have he : (finrank ℝ U:ℝ) + 1 ≤ (d:ℝ) := by exact_mod_cast hdim
      linarith
    · intro v hv i
      let t := dot u v / energy u
      let w := v - t • u
      have hw : w ∈ U := by
        refine Submodule.mem_inf.mpr ⟨V.sub_mem hv (V.smul_mem _ hu), LinearMap.mem_ker.mpr ?_⟩
        rw [show w = v - t • u from rfl, map_sub, map_smul, dot_self, smul_eq_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn.ne').symm
      have hp := energy_add w u t (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2)
      have he : w + t • u = v := sub_add_cancel _ _
      rw [he] at hp
      have hv' : w i + t * u i = v i := congrFun he i
      have hp' : 2 * t * u i - t^2 * energy u ≤ (u i)^2 * (energy u)⁻¹ := by
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ hn).mpr
        nlinarith [sq_nonneg (t*energy u - u i)]
      linarith [hcoord w hw i]

theorem diagonal (W : Submodule ℝ (ι → ℝ)) (v : ι → ι → ℝ)
    (hw : ∀ i, v i ∈ W) (he : ∀ i, energy (v i) ≤ 1) :
    (∑ i, (v i i)^2) ≤ (finrank ℝ W:ℝ) := by
  obtain ⟨m,hm,hcoord⟩ := envelope W
  refine (Finset.sum_le_sum ?_).trans hm
  intro i _
  have h := hcoord (v i i • v i) (W.smul_mem _ (hw i)) i
  rw [Pi.smul_apply, smul_eq_mul, energy_smul] at h
  nlinarith [mul_le_mul_of_nonneg_left (he i) (sq_nonneg (v i i))]

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

def restrictRows (f : ι → X →ₗ[ℝ] ℝ) (T : Finset ι) : X →ₗ[ℝ] (↥T → ℝ) :=
  LinearMap.pi (fun i : T => f i.val)

def rowRank (f : ι → X →ₗ[ℝ] ℝ) (T : Finset ι) : ℕ :=
  finrank ℝ (LinearMap.range (restrictRows f T))

/-- Support witnesses need not be equal. Neither full row rank nor
invertibility of any Gram matrix is required. -/
theorem sublist (f : ι → X →ₗ[ℝ] ℝ) (x : ι → X)
    (h : ∀ i, (∑ j, (f j (x i))^2) ≤ 1) (T : Finset ι) :
    (∑ i ∈ T, (f i (x i))^2) ≤ (rowRank f T:ℝ) := by
  rw [← Finset.sum_coe_sort]
  apply diagonal (LinearMap.range (restrictRows f T)) (fun i : T => restrictRows f T (x i.val))
  · intro i
    exact ⟨x i.val, rfl⟩
  · intro i
    change (∑ j : T, (f j.val (x i.val))^2) ≤ 1
    rw [Finset.sum_coe_sort T (fun j => (f j (x i.val))^2)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun _ _ _ => sq_nonneg _)).trans (h i.val)

end Oda.Parity
