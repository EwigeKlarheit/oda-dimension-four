import Moment
import Inverse
import Mathlib.Analysis.Convex.Combination

/-! A physical point of the scaled polytope: no metric, contact vectors,
perturbation data or separating-hyperplane premise in the conclusion. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity
variable {W X : Type*} [Fintype W] [Nonempty W] [AddCommGroup X] [Module ℝ X]

def width (v : W → X) (u : X →ₗ[ℝ] ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => u (v i))

theorem width_at (v : W → X) (u : X →ₗ[ℝ] ℝ) : ∃ i, u (v i) = width v u := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => u (v i))
  exact ⟨i,hi.symm⟩

theorem width_le (v : W → X) (u : X →ₗ[ℝ] ℝ) (i : W) :
    u (v i) ≤ width v u := Finset.le_sup' (fun j => u (v j)) (Finset.mem_univ i)

theorem width_positive {v : W → X} (hsym : ∀ i, ∃ j, v j = -v i)
    (hfull : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (u : X →ₗ[ℝ] ℝ) (hu : u ≠ 0) : 0 < width v u := by
  obtain ⟨i,hi⟩ := hfull u hu
  obtain ⟨j,hj⟩ := hsym i
  have h := width_le v u j
  rw [hj,map_neg] at h
  rcases lt_or_gt_of_ne hi with hl|hl
  · exact (neg_pos.mpr hl).trans_le h
  · exact hl.trans_le (width_le v u i)

namespace Average
variable (L : Average W)

omit [Nonempty W] [Fintype W] in
theorem weight_nn (i : W) : 0 ≤ L.weight i := by
  classical
  exact L.pos (Pi.single i 1) (fun j => by by_cases h : j = i <;> simp [h,Pi.single_apply])

omit [Nonempty W] in
theorem abs_bound (f : W → ℝ) (h : L.eval (fun i => (f i)^2) ≤ 1) :
    (∑ i, L.weight i * |f i|) ≤ 1 := by
  rw [← L.expand (fun i => |f i|)]
  have he : L.eval ((2:ℝ) • (fun i => |f i|)) ≤ L.eval ((fun i => (f i)^2) + 1) := by
    apply L.mono
    intro i
    change 2 * |f i| ≤ (f i)^2 + 1
    nlinarith [sq_nonneg (|f i| - 1),sq_abs (f i)]
  rw [map_smul,map_add,L.one,smul_eq_mul] at he
  linarith

theorem in_hull {v : W → X} (hsym : ∀ i, ∃ j, v j = -v i)
    (f : X →ₗ[ℝ] ℝ) {b : ℝ} (hb : 0 < b)
    (hf : f (L.moment v b f) ≤ b) :
    ∃ x ∈ convexHull ℝ (Set.range v), L.moment v b f = b • x := by
  classical
  rw [L.moment_sq] at hf
  have hle : L.eval (fun i => (f (v i))^2) ≤ 1 :=
    le_of_mul_le_mul_left (by simpa using hf) hb
  let d := fun i => L.weight i * |f (v i)|
  let a : Option W → ℝ := fun i => i.elim (1 - ∑ j, d j) d
  let z : Option W → X := fun i => i.elim 0 (fun j => if f (v j) < 0 then -v j else v j)
  let S := convexHull ℝ (Set.range v)
  have hv (i : W) : v i ∈ S := subset_convexHull ℝ _ (Set.mem_range_self _)
  have hn (i : W) : -v i ∈ S := by obtain ⟨j,hj⟩ := hsym i; rw [← hj]; exact hv _
  have h0 : (0:X) ∈ S := by
    obtain ⟨i⟩ := ‹Nonempty W›
    have h := convex_convexHull ℝ (Set.range v) (hv i) (hn i)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa using h
  have ha : ∀ i ∈ Finset.univ, 0 ≤ a i := by
    rintro (_|i) _
    · exact sub_nonneg.mpr (L.abs_bound _ hle)
    · exact mul_nonneg (L.weight_nn i) (abs_nonneg _)
  have hz : ∀ i ∈ Finset.univ, z i ∈ S := by
    rintro (_|i) _
    · exact h0
    · change (if _ then _ else _) ∈ S
      split
      · exact hn i
      · exact hv i
  have hs : ∑ i, a i = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  refine ⟨_,(convex_convexHull ℝ (Set.range v)).sum_mem ha hs hz,?_⟩
  rw [Fintype.sum_option]
  change (∑ i, (b * L.weight i * f (v i)) • v i) =
    b • (a none • (0:X) + ∑ i, d i • (if f (v i) < 0 then -v i else v i))
  rw [smul_zero,zero_add,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold d
  by_cases h : f (v i) < 0
  · rw [if_pos h,abs_of_neg h,mul_neg,neg_smul,smul_neg,smul_neg,smul_neg,neg_neg,smul_smul,mul_assoc]
  · rw [if_neg h,abs_of_nonneg (le_of_not_gt h),smul_smul,mul_assoc]

end Average

namespace Selling.Realization
variable {M : Type*} [AddCommGroup M] {G : Metric M} {A : Realization G X} {z : M}

theorem odd_ne (f : X →ₗ[ℝ] ℝ) (hf : A.oddOn z f) : f ≠ 0 := by
  obtain ⟨u,⟨k,hk⟩,rfl⟩ := hf
  intro he
  have ht := A.row u z
  rw [he,LinearMap.zero_apply] at ht
  have hz : u z = 0 := by exact_mod_cast ht.symm
  omega

include A in
theorem rank_four (B : K4 ≃+ M) : finrank ℝ X ≤ 4 := by
  let F := fun i => A.e (generators B i)
  let S := Submodule.span ℝ (Set.range F)
  have hS : S = ⊤ := by
    have hsub : Submodule.span ℝ (Set.range A.e) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      rw [coord_expansion B m,map_sum]
      apply S.sum_mem
      intro i _
      rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ]
      exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    exact eq_top_iff.mpr (fun x _ => hsub (A.spans x))
  have h : finrank ℝ S ≤ 4 := by simpa using finrank_range_le_card (R := ℝ) F
  rw [hS,finrank_top] at h
  exact h

variable [FiniteDimensional ℝ X] {v : W → X} {cap : Fin 4 → ℝ}

/-- Sharp parity covering in rank four. J is given by a finite symmetric
spanning family v. width v is its actual support function. The only
threshold premise is the rank of the strict reciprocal superlevels. -/
theorem parity_polytope (B : K4 ≃+ M) (hz : ¬∃ m : M, z = (2:ℤ) • m)
    (hsym : ∀ i, ∃ j, v j = -v i)
    (hfull : ∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0)
    (hc : ∀ k, 0 < cap k)
    (prof : Profile (A.oddOn z) (width v) cap) :
    ∃ w : M, ∃ x ∈ convexHull ℝ (Set.range v),
      A.e (z+(2:ℤ) • w) = (∑ k, cap k) • x := by
  let b := ∑ k, cap k
  have hb : 0 < b := Finset.sum_pos (fun k _ => hc k) Finset.univ_nonempty
  have h₀ : ∀ k, 0 ≤ cap k := fun k => (hc k).le
  have hp : ∀ f, A.oddOn z f → 0 < width v f :=
    fun f hf => width_positive hsym hfull f (odd_ne f hf)
  obtain ⟨L,hL⟩ := simultaneous v (A.rank_four B) h₀ hb hp
    (fun f _ => width_at v f) prof
  let D : DualMetric X := {
    j := L.moment v b
    symm := fun f g => L.moment_symm v b g f
    positive := nonsingular L (Coordinates.four B) hb hz hfull (fun f _ => width_le v f) hL
  }
  have hl (f) (hf : A.oddOn z f) : width v f ≤ f (D.j f) := by
    change width v f ≤ f (L.moment v b f)
    rw [L.moment_sq]
    exact hL f hf
  obtain ⟨_,w,hw⟩ := sharp_lattice (D.definite A (Coordinates.four B)) B hz hp
    (fun f hf _ hu => D.inv_lower f (hp f hf) (hl f hf) hu) prof h₀
  let y := A.e (z+(2:ℤ) • w)
  have hq : D.inv y (D.j (D.inv y)) ≤ b := by rw [D.right]; exact hw
  obtain ⟨x,hx,he⟩ := L.in_hull hsym (D.inv y) hb hq
  exact ⟨w,x,hx,(D.right y).symm.trans he⟩

end Selling.Realization
end Oda.Parity
