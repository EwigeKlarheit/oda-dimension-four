import Tilt

/-! Smooth vertex charts have a well-defined global array of conical
coordinates for each covector. The array is independent of which vertex
is selected on a shared face. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I V X M : Type*} [Fintype I] [Fintype V] [Nonempty V]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup M]

def doubled (e : M →+ X) (z : M) (P : V → M) (v : V) :=
  e (P v) + e (P v) - e z

def coord (e : M →+ X) (s : V → I → M) (v : V) (u : X →ₗ[ℝ] ℝ) (i : I) :=
  -u (e (s v i))

/-- Normalized local smoothness data, using zero steps at inactive facets.
'covered' says the indicated vertices exhaust the half-space intersection.
No fan incidence or generic perturbation is an input. -/
structure Chart (e : M →+ X) (z : M) (P : V → M) (s : V → I → M)
    (r : I → X →ₗ[ℝ] ℝ) (d : I → ℤ) : Prop where
  feasible : ∀ v i, r i (doubled e z P v) ≤ d i
  covered : ∀ x, (∀ i, r i x ≤ d i) → x ∈ convexHull ℝ (Set.range (doubled e z P))
  inactive : ∀ v i, r i (doubled e z P v) ≠ d i → s v i = 0
  diag : ∀ v i, r i (doubled e z P v) = d i → r i (e (s v i)) = -1
  off : ∀ v i j, r i (doubled e z P v) = d i → i ≠ j → r i (e (s v j)) = 0
  expand : ∀ v x, x = ∑ i, (-r i x) • e (s v i)

variable {e : M →+ X} {z : M} {P : V → M} {s : V → I → M}
  {d : I → ℤ} {r : I → X →ₗ[ℝ] ℝ} {v w : V} {u : X →ₗ[ℝ] ℝ}

theorem advance (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i = 0 → b i ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t*b i ≤ a i := by
  classical
  have ht : ∀ S : Finset I, ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t*b i ≤ a i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨t,ht,hs⟩ := ih
      by_cases hb : 0 < b i
      · have hai := (ha i).lt_of_ne (fun he => hb.not_ge (h i he.symm))
        have ht' : 0 < min t (a i / b i) := lt_min ht (div_pos hai hb)
        refine ⟨_,ht',?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hm
        · exact (le_div_iff₀ hb).mp (min_le_right _ _)
        · rcases le_or_gt 0 (b j) with hp|hp
          · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (hs j hm)
          exact (mul_nonpos_of_nonneg_of_nonpos ht'.le hp.le).trans (ha j)
      · refine ⟨t,ht,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hm
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hb)).trans (ha j)
        exact hs j hm
  simpa using ht Finset.univ

variable (C : Chart e z P s r d)
include C

omit [Fintype V] [Nonempty V] in
theorem expand_row (v : V) (u : X →ₗ[ℝ] ℝ) (x : X) :
    u x = ∑ i, coord e s v u i * r i x := by
  conv => lhs; rw [C.expand v x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,coord]
  ring

omit [Fintype V] [Nonempty V] in
theorem vertex_cost (v : V) (u : X →ₗ[ℝ] ℝ) :
    u (doubled e z P v) = value d (coord e s v u) := by
  rw [expand_row C v u,value]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : r i (doubled e z P v) = d i
  · rw [hi,mul_comm]
  simp [coord,C.inactive v i hi]

theorem coord_nonneg (hv : width (doubled e z P) u = u (doubled e z P v)) (j : I) :
    0 ≤ coord e s v u j := by
  let Y := doubled e z P
  let t := e (s v j)
  obtain ⟨δ,hδ,h⟩ := advance (fun i => (d i:ℝ) - r i (Y v)) (fun i => r i t)
    (fun i => sub_nonneg.mpr (C.feasible v i)) (by
      intro i h
      have he := (sub_eq_zero.mp h).symm
      by_cases hij : i = j
      · subst j
        dsimp [t]
        rw [C.diag v i he]
        norm_num
      exact (C.off v i j he hij).le)
  have hi : Y v + δ • t ∈ convexHull ℝ (Set.range Y) := C.covered _ (by
    intro i
    rw [map_add,map_smul,smul_eq_mul]
    rw [add_comm]; exact le_sub_iff_add_le.mp (h i))
  have hu : Set.range Y ⊆ u ⁻¹' Set.Iic (u (Y v)) := by
    rintro _ ⟨w,rfl⟩
    exact (width_le Y u w).trans hv.le
  have hc : u (Y v + δ • t) ≤ u (Y v) :=
    convexHull_min hu ((convex_Iic (u (Y v))).linear_preimage u) hi
  rw [map_add,map_smul,smul_eq_mul] at hc
  change 0 ≤ -u t
  exact neg_nonneg.mpr (nonpos_of_mul_nonpos_right (by linarith : δ*u t ≤ 0) hδ)

theorem coord_agree (hv : width (doubled e z P) u = u (doubled e z P v))
    (hw : width (doubled e z P) u = u (doubled e z P w)) :
    coord e s v u = coord e s w u := by
  classical
  let Y := doubled e z P
  have h₀ : ∑ i, coord e s v u i * ((d i:ℝ) - r i (Y w)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← expand_row C v u (Y w),← hw,hv,vertex_cost C v u,value]
    simp [mul_comm]
  have fact := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (coord_nonneg C hv i)
      (sub_nonneg.mpr (C.feasible w i)))).mp h₀
  funext j
  have hh (i) : coord e s v u i ≠ 0 → r i (Y w) = d i := fun hi =>
    (sub_eq_zero.mp ((mul_eq_zero.mp (fact i (Finset.mem_univ i))).resolve_left hi)).symm
  change coord e s v u j = -u (e (s w j))
  rw [expand_row C v u,Finset.sum_eq_single j]
  · by_cases hj : coord e s v u j = 0
    · simp [hj]
    rw [C.diag w j (hh j hj)]
    ring
  · intro i _ hij
    by_cases hi : coord e s v u i = 0
    · simp [hi]
    rw [C.off w i j (hh i hi) hij,mul_zero]
  · simp

end Oda.Parity.Wall

