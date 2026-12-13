import Strip

/-! Rank-three primal transference with all reciprocal thresholds. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling.Realization
variable {X M : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {G : Metric M} (A : Realization G X) {a b c : M}

include A in
theorem rank_three [FiniteDimensional ℝ X] (H : Basis3 a b c) :
    finrank ℝ X ≤ 3 := by
  have h := A.dim H
  rw [finrank_prod,finrank_self] at h
  omega

variable {A} [FiniteDimensional ℝ X] {z : M}
  {support : (X →ₗ[ℝ] ℝ) → ℝ} {cap : Fin 3 → ℝ}

theorem sharp_three (H : Basis3 a b c)
    (hp : ∀ f, A.oddOn z f → 0 < support f)
    (hm : ∀ f, A.oddOn z f → ∀ L : ℝ,
      (∀ x, (f x)^2 ≤ L * A.form x x) → support f ≤ L)
    (prof : Profile (A.oddOn z) support cap) (hc : ∀ k, 0 ≤ cap k) :
    ∃ w : M, A.form (A.e (z+(2:ℤ) • w)) (A.e (z+(2:ℤ) • w)) ≤ ∑ k, cap k := by
  classical
  obtain ⟨f,p,w,hp₀,hE,hw⟩ := decomposition G H z
  let v := z+(2:ℤ) • w
  let u := fun i => A.ext (f i)
  let g := fun i => √(p i) • u i
  let s := fun i => if f i v = 0 then 0 else 1/support (u i)
  let m := fun i => if f i v = 0 then 0 else p i*support (u i)
  have ho (i : Fin 6) (hi : f i v ≠ 0) : A.oddOn z (u i) := by
    refine ⟨f i, ?_,rfl⟩
    rcases (hw i).resolve_left hi with h | h
    · simp only [two_zsmul,map_add] at h
      exact ⟨-f i w,by omega⟩
    · simp only [two_zsmul,map_add] at h
      exact ⟨-f i w-1,by omega⟩
  have ht : Threshold u s cap := by
    apply prof.threshold (A.rank_three H)
    intro i
    by_cases hi : f i v = 0
    · exact Or.inr (by simpa [s,hi] using hc)
    · exact Or.inl ⟨ho i hi,by simp [s,hi]⟩
  have hs (i) : 0 ≤ s i := by
    unfold s
    split
    · exact le_rfl
    · next h => exact div_nonneg zero_le_one (hp _ (ho _ h)).le
  have hnorm (x : X) : (∑ j, (g j x)^2) = A.form x x := by
    rw [A.parseval f p hE]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g,u,LinearMap.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt (hp₀ j)]
  have hlocal (i) (L : ℝ) (hl : 0 ≤ L)
      (h : ∀ x, (g i x)^2 ≤ L * ∑ j, (g j x)^2) : m i ≤ L := by
    unfold m
    split
    · exact hl
    · next hn =>
      rcases (hp₀ i).eq_or_lt with e|hi
      · simpa [← e] using hl
      have hu : support (u i) ≤ L / p i := by
        apply hm _ (ho i hn)
        intro x
        have hv := h x
        rw [hnorm] at hv
        simp only [g,LinearMap.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt hi.le] at hv
        rw [div_mul_eq_mul_div,le_div_iff₀ hi,mul_comm]
        exact hv
      rwa [mul_comm,← le_div_iff₀ hi]
  let D : RankData m s cap := {
    rk := rowRank u
    dim := ht.dim
    total := fun T => (local_budget g m hlocal T).trans
      (by exact_mod_cast rank_scale_le u (fun i => √(p i)) T)
    threshold := by
      intro T k hk t _ hall
      obtain ⟨i,hi,hq⟩ := ht.witness T k hk
      exact (hall i hi).trans_le hq
  }
  have he (i : Fin 6) : m i * s i = p i * (f i v:ℝ)^2 := by
    by_cases h : f i v = 0
    · simp [m,s,h]
    · have hv : (f i v:ℝ)^2 = 1 := by
        rcases (hw i).resolve_left h with h'|h' <;> simp [v,h']
      rw [hv]
      simp only [m,s,if_neg h,mul_one_div,mul_div_cancel_right₀ (p i) (hp _ (ho _ h)).ne',mul_one]
  have hd := D.budget hs hc
  simp_rw [he] at hd
  exact ⟨w,by rw [A.agrees,hE]; exact hd⟩

end Oda.Parity.Selling.Realization
