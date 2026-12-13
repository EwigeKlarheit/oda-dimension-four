import Along

/-! From odd endpoint growth to odd support of the actual lens.
A finite-support averaging argument: put weights on pairs of vertices.
The compatibility tests are indexed by *all* real covectors. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I V X : Type*} [Fintype V] [Nonempty V] [AddCommGroup X] [Module ℝ X]
  {Y : V → X} {f : X →ₗ[ℝ] ℝ} {c : ℝ}

def probe (Y : V → X) (f : X →ₗ[ℝ] ℝ) (c : ℝ) (u : X →ₗ[ℝ] ℝ) (b : V × V) :=
  u (Y b.1) + (u+f) (Y b.2) - c

theorem pair_test (h : ∀ u, c ≤ width Y u + width Y (u+f)) :
    ∃ L : Average (V × V), ∀ u, 0 ≤ L.eval (probe Y f c u) := by
  apply average_exists
  intro ι _ U a ha t ht
  let T := ∑ i, a i
  have ht' : 0 ≤ T := Finset.sum_nonneg (fun i _ => ha i)
  rcases ht'.eq_or_lt with he|hp
  · have hz : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp he.symm i (Finset.mem_univ i)
    obtain ⟨v⟩ := ‹Nonempty V›
    simpa [hz] using ht (v,v)
  let u : X →ₗ[ℝ] ℝ := T⁻¹ • ∑ i, a i • U i
  obtain ⟨i,hi⟩ := width_at Y u
  obtain ⟨j,hj⟩ := width_at Y (u+f)
  have h₀ := h u
  rw [← hi,← hj] at h₀
  have h₁ : 0 ≤ T * (u (Y i) + (u+f) (Y j) - c) := mul_nonneg hp.le (sub_nonneg.mpr h₀)
  have hu (x) : T * u x = ∑ k, a k * U k x := by
    simp only [u,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,
      ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have hh := ht (i,j)
  simp only [probe,LinearMap.add_apply,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at hh
  rw [← Finset.sum_mul,← Finset.sum_mul] at hh
  rw [LinearMap.add_apply,mul_sub,mul_add,mul_add,hu,hu] at h₁
  exact h₁.trans hh

def mean (L : Average V) (Y : V → X) : X := ∑ i, L.weight i • Y i

omit [Nonempty V] in
theorem mean_eval (L : Average V) (Y : V → X) (u : X →ₗ[ℝ] ℝ) :
    u (mean L Y) = L.eval (fun i => u (Y i)) := by
  simp only [mean,map_sum,map_smul,smul_eq_mul,L.expand (fun i => u (Y i))]

theorem lens (h : ∀ u, c ≤ width Y u + width Y (u+f))
    (r : I → X →ₗ[ℝ] ℝ) (d : I → ℝ) (hY : ∀ v i, r i (Y v) ≤ d i) :
    ∃ x : X, (∀ i, |r i x| ≤ d i) ∧ c ≤ f x := by
  obtain ⟨L,hL⟩ := pair_test h
  let x := mean L (fun t => Y t.2)
  let y := mean L (fun t => Y t.1)
  have hh (u : X →ₗ[ℝ] ℝ) : 0 ≤ u (y+x) + f x - c := by
    have he : probe Y f c u =
        (fun t : V × V => u (Y t.1)) + (fun t => u (Y t.2)) +
        (fun t => f (Y t.2)) - (fun _ => c) := by
      ext t
      simp [probe,add_assoc]
    have hp := hL u
    rw [he,map_sub,map_add,map_add,L.const_eval] at hp
    dsimp only [x,y]
    rw [map_add,mean_eval,mean_eval,mean_eval]
    exact hp
  refine ⟨x,?_,by simpa [sub_nonneg] using hh 0⟩
  intro i
  have he : r i (y+x) = 0 := by
    by_contra hn
    have hi := hh (((c-f x-1) / r i (y+x)) • r i)
    rw [LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn] at hi
    linarith
  have upper (v : V × V → V) : r i (mean L (fun t => Y (v t))) ≤ d i := by
    rw [mean_eval,← L.const_eval (d i)]
    exact L.mono (fun t => hY (v t) i)
  rw [map_add] at he
  have hy : r i y ≤ d i := upper Prod.fst
  exact abs_le.mpr ⟨by linarith,upper Prod.snd⟩
end Oda.Parity.Wall

