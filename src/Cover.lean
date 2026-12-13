import Chart

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {ι ξ κ σ α X M : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {n : ℕ}

/-- A polytope described by linear inequalities on a lattice. -/
def inside (e : M →+ X) (r : σ → X →ₗ[ℝ] ℝ) (h : σ → ℝ) (m : M) : Prop :=
  ∀ j, r j (e m) ≤ h j

def depth (z : M) (e : M →+ X) (r : σ → X →ₗ[ℝ] ℝ) (h : σ → ℝ) (j : σ) : ℝ :=
  2 * h j - r j (e z)

/-- The parity representative is converted to an actual pair. No further
geometric hypotheses, in particular no integrality or smoothness of the
facets, enter this conversion. -/
theorem pair_of_strip {e : M →+ X} {r : σ → X →ₗ[ℝ] ℝ} {h : σ → ℝ} {z w : M}
    (hd : ∀ j, 0 ≤ depth z e r h j)
    (hs : ∀ j, (r j (e (z + (2:ℤ) • w)))^2 ≤ (depth z e r h j)^2) :
    ∃ p q, inside e r h p ∧ inside e r h q ∧ p + q = z := by
  refine ⟨z+w,-w,?_,?_,add_neg_cancel_right z w⟩
  · intro j
    have ha := le_of_sq_le_sq (hs j) (hd j)
    simp only [two_zsmul, map_add, depth] at ha ⊢
    linarith
  · intro j
    have hsq : (-(r j (e (z + (2:ℤ) • w))))^2 ≤ (depth z e r h j)^2 :=
      by rw [neg_sq]; exact hs j
    have ha := le_of_sq_le_sq hsq (hd j)
    simp only [two_zsmul, map_add, map_neg, depth] at ha ⊢
    linarith

/-- Uniform depth specialization requires no ordering of the test rows. -/
theorem uniform_threshold [FiniteDimensional ℝ X]
    (f : ι → X →ₗ[ℝ] ℝ) (score : ι → ℝ) {b : ℝ}
    (hdim : finrank ℝ X ≤ n) (hs : ∀ i, score i ≤ b) :
    Threshold f score (fun _ : Fin n => b) where
  dim T := (LinearMap.finrank_range_le (restrictRows f T)).trans hdim
  witness T k hk := by
    by_cases he : T.Nonempty
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,hs i⟩
    · have hz : LinearMap.range (restrictRows f T) = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨x,rfl⟩
        change restrictRows f T x = 0
        funext j
        exact (he ⟨j.val,j.property⟩).elim
      unfold rowRank at hk
      rw [hz,finrank_bot] at hk
      omega

namespace Frame.Chart

variable [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ξ] [Fintype κ]
  {D : Frame M α ι} {z : M} {e : M →+ X} (C : D.Chart z e)
  {R : ℝ} {u : ξ → X →ₗ[ℝ] ℝ} {v : κ → X →ₗ[ℝ] ℝ}

/-- Geometric inputs to the rounding step, not its expected cost bound. -/
structure Bounds : Prop where
  positive : ∀ i, 0 < D.height i
  nonnegative : ∀ i, 0 ≤ D.c i
  foot : D.height none ≤ D.s₂
  shortest : ∀ i, D.s₂ ≤ D.k₂ i + (C.f (some i) C.y)^2 * D.s₂
  dominates : ∀ i, D.height (some i) ≤ D.k₂ i + (C.f (some i) C.y)^2 * D.s₂

theorem metric (B : C.Bounds) : D.Metric z (fun m => C.cost (e m)) where
  positive := B.positive
  nonnegative := B.nonnegative
  foot := B.foot
  shortest i := by rw [← C.lift_value]; exact B.shortest i
  dominates i := by rw [← C.lift_value]; exact B.dominates i
  pythagoras := C.pythagoras

/-- Finite version of R9 (10), conditional on an attained contact identity,
shortest-row kernel chart and its metric bounds. The polar tests can be
arbitrary; R is not assumed to fit within the final budget. -/
theorem cover {cap : Fin n → ℝ}
    (B : C.Bounds) (W : D.Tests C.f) (A : Contacts u v R)
    (hker : Threshold C.f D.score cap) (hdual : Threshold u A.score cap)
    (hc : ∀ k, 0 ≤ cap k) :
    ∃ w : M, ∀ f : X →ₗ[ℝ] ℝ,
      (∀ x, (f x)^2 ≤ R^2 * C.cost x) →
      (f (e (z + (2:ℤ) • w)))^2 ≤ (∑ k, cap k)^2 := by
  have hR := A.dual hdual hc
  have hD := D.liftedData W B.nonnegative hker
  obtain ⟨t,_,_,hcost⟩ := D.primal (C.metric B) hD hc
  refine ⟨D.offset (D.coeff t), ?_⟩
  intro f hf
  apply (hf _).trans
  rw [sq (∑ k, cap k)]
  exact (mul_le_mul_of_nonneg_left hcost (sq_nonneg R)).trans
    (mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg (fun i _ => hc i)))

theorem split {r : σ → X →ₗ[ℝ] ℝ} {h : σ → ℝ} {cap : Fin n → ℝ}
    (B : C.Bounds) (W : D.Tests C.f) (A : Contacts u v R)
    (hker : Threshold C.f D.score cap) (hdual : Threshold u A.score cap)
    (hc : ∀ k, 0 ≤ cap k) (hb : ∑ k, cap k ≤ 1)
    (hd : ∀ j, 0 < depth z e r h j)
    (hpolar : ∀ j x, (r j x)^2 ≤ (depth z e r h j)^2 * (R^2 * C.cost x)) :
    ∃ p q, inside e r h p ∧ inside e r h q ∧ p + q = z := by
  obtain ⟨w,hw⟩ := C.cover B W A hker hdual hc
  apply pair_of_strip (w := w) (fun j => (hd j).le)
  intro j
  let δ := depth z e r h j
  have hp : 0 < δ^2 := sq_pos_of_pos (hd j)
  have he (x : X) : ((δ⁻¹ • r j) x)^2 = (r j x)^2 / δ^2 := by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_pow, inv_pow, div_eq_mul_inv, mul_comm]
  have hj := hw (δ⁻¹ • r j) (fun x => by
    rw [he]
    exact (div_le_iff₀ hp).mpr ((hpolar j x).trans_eq (mul_comm _ _)))
  rw [he] at hj
  have hc0 := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hc k)
  have hs : (∑ k, cap k)^2 ≤ 1 := by nlinarith
  simpa only [one_mul] using (div_le_iff₀ hp).mp (hj.trans hs)

/-- When all odd row heights are at least four, the two budget conditions
reduce to constant scores. In particular there is no hidden need to sort
the full set of odd lattice functionals. -/
theorem split_four [FiniteDimensional ℝ X] {r : σ → X →ₗ[ℝ] ℝ} {h : σ → ℝ}
    (hdim : finrank ℝ X ≤ 4)
    (B : C.Bounds) (W : D.Tests C.f) (A : Contacts u v R)
    (hK : ∀ i, 4 ≤ D.height i)
    (hU : ∀ i, 4 * A.ell₂ i ≤ (u i (A.witness i))^2)
    (hd : ∀ j, 0 < depth z e r h j)
    (hpolar : ∀ j x, (r j x)^2 ≤ (depth z e r h j)^2 * (R^2 * C.cost x)) :
    ∃ p q, inside e r h p ∧ inside e r h q ∧ p + q = z := by
  have h1 : Threshold C.f D.score (fun _ : Fin 4 => 1/4) :=
    uniform_threshold _ _ hdim (fun i => one_div_le_one_div_of_le (by norm_num) (hK i))
  have h2 : Threshold u A.score (fun _ : Fin 4 => 1/4) := by
    apply uniform_threshold _ _ hdim
    intro i
    apply (div_le_iff₀ (sq_pos_of_pos (A.positive i))).mpr
    linarith [hU i]
  exact C.split B W A h1 h2 (by intro k; norm_num) (by norm_num) hd hpolar

end Frame.Chart
end Oda.Parity
