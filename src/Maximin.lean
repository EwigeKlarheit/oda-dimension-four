import Positive

/-! A dual seminorm from a single common distribution on support points.
No choice of an optimizer over positive-definite matrices is needed. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity

variable {X W : Type*} [AddCommGroup X] [Module ℝ X]
  {n : ℕ} {cap : Fin n → ℝ}
  {odd : (X →ₗ[ℝ] ℝ) → Prop} {support : (X →ₗ[ℝ] ℝ) → ℝ}

theorem weighted_bound {ι : Type*} [Fintype ι]
    (f : ι → X →ₗ[ℝ] ℝ) (a : ι → ℝ) (x : ι → X)
    {M : ℝ} (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i)
    (hh : ∀ i, 0 < f i (x i))
    (hc : ∀ k, 0 ≤ cap k)
    (ht : Threshold f (fun i => 1 / f i (x i)) cap)
    (h : ∀ i, (∑ j, a j * (f j (x i))^2) ≤ M) :
    (∑ i, a i * f i (x i)) ≤ (∑ k, cap k) * M := by
  have sumdiv (g : ι → ℝ) : (∑ i, g i / M) = (∑ i, g i)/M := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  let c := fun i => √(a i/M)
  have he (i : ι) (y : X) : (c i * f i y)^2 = a i * (f i y)^2 / M := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg (ha i) hM.le),div_mul_eq_mul_div]
  have hn : ∀ i, (∑ j, (c j * f j (x i))^2) ≤ 1 := by
    intro i
    simp_rw [he]
    rw [sumdiv,div_le_iff₀ hM,one_mul]
    exact h i
  have hd := (evalRankData f c x ht hn).budget (fun i =>
    div_nonneg zero_le_one (hh i).le) hc
  have hv (i : ι) : (c i * f i (x i))^2 * (1/f i (x i)) = a i*f i (x i)/M := by
    rw [he,div_mul_eq_mul_div,mul_assoc,sq,mul_assoc,mul_one_div,
        div_self (hh i).ne',mul_one]
  simp_rw [hv] at hd
  rwa [sumdiv,div_le_iff₀ hM] at hd

variable [FiniteDimensional ℝ X]
theorem simultaneous [Fintype W] [Nonempty W] (v : W → X)
    (hd : finrank ℝ X ≤ n)
    (hc : ∀ k, 0 ≤ cap k) (hB : 0 < ∑ k, cap k)
    (hs : ∀ f, odd f → 0 < support f)
    (hat : ∀ f, odd f → ∃ i, f (v i) = support f)
    (prof : Profile odd support cap) :
    ∃ L : Average W, ∀ f, odd f → support f ≤
      (∑ k, cap k) * L.eval (fun x => (f (v x))^2) := by
  let B := ∑ k, cap k
  let p : {u // odd u} → W → ℝ :=
    fun u x => B * (u.val (v x))^2 - support u.val
  have ht : ∀ (ι : Type) [Fintype ι] (f : ι → {u // odd u}) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) → ∀ t : ℝ, (∀ x, (∑ i, a i * p (f i) x) ≤ t) → 0 ≤ t := by
    intro ι hι f a ha t ht
    by_contra! hn
    let g : ι → X →ₗ[ℝ] ℝ := fun i => (f i).val
    let E := fun x : W => ∑ i, a i * (g i (v x))^2
    let C := ∑ i, a i * support (g i)
    have he (x : W) : B * E x - C ≤ t := by
      apply le_trans _ (ht x)
      unfold E C
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      change B*(a i*(g i (v x))^2)-a i*support (g i) =
        a i * (B*(g i (v x))^2-support (g i))
      ring
    obtain ⟨x₀⟩ := ‹Nonempty W›
    have hc0 : 0 ≤ B * E x₀ :=
      mul_nonneg hB.le (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _)))
    let M := (C+t/2)/B
    have hM : 0 < M := div_pos (by linarith [he x₀]) hB
    choose x hx using fun i => hat (g i) (f i).property
    have hw : C ≤ B*M := by
      have hw' : (∑ i, a i*g i (v (x i))) ≤ B*M := by
        refine weighted_bound (cap := cap) g a (fun i => v (x i)) hM ha ?_ hc ?_ ?_
        · intro i
          rw [hx]; exact hs _ (f i).property
        · apply prof.threshold hd
          intro i
          exact Or.inl ⟨(f i).property,by rw [hx]⟩
        · intro i
          change E (x i) ≤ (C+t/2)/B
          rw [le_div_iff₀ hB,mul_comm]
          linarith [he (x i)]
      simp_rw [hx] at hw'
      exact hw'
    unfold M at hw
    rw [mul_div_cancel₀ _ hB.ne'] at hw
    linarith
  obtain ⟨L,hL⟩ := average_exists p ht
  refine ⟨L,fun f hf => ?_⟩
  have he : p ⟨f,hf⟩ = B • (fun x => (f (v x))^2) - (fun _ => support f) := rfl
  have hh := hL ⟨f,hf⟩
  rw [he,map_sub,map_smul,L.const_eval,smul_eq_mul,sub_nonneg] at hh
  exact hh

end Oda.Parity
