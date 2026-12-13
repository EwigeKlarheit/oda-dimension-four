import Smooth

/-! A weaker, dimension-free tilt estimate. A doubled slack may now
vanish, even on several faces. Only slack exactly one is excluded. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
open Selling
variable {I : Type*} [Fintype I] {d : I → ℤ} {u v : I → ℝ} {x : ℝ}

theorem lower2 {a : I → ℤ} (hd : ∀ i, d i = 0 ∨ 2 ≤ d i)
    (ha : ∑ i, d i*a i = 1) : 2 ≤ neg d a := by
  have helper (b : I → ℤ) : pos d b = 0 ∨ 2 ≤ pos d b := by
    let m := fun i => d i * max (b i) 0
    by_cases h : ∀ i, m i = 0
    · exact Or.inl (Finset.sum_eq_zero (fun i _ => h i))
    push Not at h
    obtain ⟨i,hi⟩ := h
    have h₁ : ∀ j, 0 ≤ m j := fun j => mul_nonneg (by have := hd j; omega) (le_max_right _ _)
    have h₂ : 2 ≤ m i := by
      have hi₁ := hd i
      unfold m at hi ⊢
      rw [mul_ne_zero_iff] at hi
      exact (show 2 ≤ d i by omega).trans
        (le_mul_of_one_le_right (by omega) (by omega))
    exact Or.inr (h₂.trans (Finset.single_le_sum (fun j _ => h₁ j) (Finset.mem_univ _)))
  have hp := helper a
  have hn : neg d a = 0 ∨ 2 ≤ neg d a := helper (fun i => -a i)
  have := balance d a
  omega

theorem pay2 (hd : ∀ i, d i = 0 ∨ 2 ≤ d i) (hx : 0 ≤ x)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (p : Piece d u v x 1) :
    2*x ≤ value d u := by
  have hd' (i) : (0:ℝ) ≤ d i := by exact_mod_cast (show 0 ≤ d i by have := hd i; omega)
  rcases p with rfl|⟨a,he,ha⟩
  · rw [mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hd' i) (hu i)
  have h : x*(neg d a:ℝ) ≤ value d u := by
    rw [neg,Int.cast_sum,Finset.mul_sum,value]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (charge_point (hu i) (hv i) (he i)) (hd' i)
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lower2 hd ha) hx) h

theorem growth3 {G : ℝ → ℝ} {c : ℝ → I → ℝ} {T : ℝ} (L : Line d G c)
    (hd : ∀ i, d i = 0 ∨ 2 ≤ d i) (ht : 0 ≤ T)
    (hm : ∀ t ∈ Set.Icc 0 T, G 0 ≤ G t) : 3*T ≤ G T := by
  have ne := Set.nonempty_Icc.mpr ht
  obtain ⟨x,hx,h₂⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 2*t))).continuousOn
  obtain ⟨y,hy,h₄⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 4*t))).continuousOn
  have m₂ : ∀ t ∈ Set.Icc 0 T, G x - 2*x ≤ G t - 2*t := fun _ h => h₂ h
  have m₄ : ∀ t ∈ Set.Icc 0 T, G y - 4*y ≤ G t - 4*t := fun _ h => h₄ h
  obtain ⟨_,e₁,p⟩ := segment L 0 (Set.left_mem_Icc.mpr ht) hx
    (by simpa using hm) (by simpa using m₂)
  obtain ⟨_,e₂,_⟩ := segment L 1 hx hy
    (by simpa using m₂) (by intro t h; push_cast; linarith [m₄ t h])
  norm_num at p e₁ e₂
  have hb := pay2 hd hx.1 (L.nn 0) (L.nn x) p
  rw [← L.cost] at hb
  linarith [m₄ T (Set.right_mem_Icc.mpr ht),hy.2]

variable {V X M : Type*} [Fintype V] [Nonempty V]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup M]
  {G : Selling.Metric M} {A : Realization G X}
  {z : M} {P : V → M} {s : V → I → M}
  {r : I → X →ₗ[ℝ] ℝ} {f : X →ₗ[ℝ] ℝ}

theorem endpoint3 (C : Chart A.e z P s r d) (hd : ∀ i, d i = 0 ∨ 2 ≤ d i)
    (u : X →ₗ[ℝ] ℝ) (hf : A.oddOn z f) :
    3 ≤ width (doubled A.e z P) u + width (doubled A.e z P) (u+f) := by
  let Y := doubled A.e z P
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (cont_line Y u f).continuousOn
  have hm : ∀ t ∈ Set.Icc (0:ℝ) 1, width Y (u + q • f) ≤ width Y (u + t • f) :=
    fun _ ht => hmin ht
  have hn : A.oddOn z (-f) := by
    obtain ⟨p,⟨a,ha⟩,rfl⟩ := hf
    refine ⟨-p,⟨-a-1,?_⟩,(map_neg A.ext p).symm⟩
    rw [AddMonoidHom.neg_apply,ha]
    ring
  obtain ⟨_,h₁⟩ := support_line C (u+q • f) hn
  obtain ⟨_,h₂⟩ := support_line C (u+q • f) hf
  have hl := growth3 h₁ hd hq.1 (by
    intro t ht
    rw [zero_smul,add_zero,smul_neg,add_assoc,← sub_eq_add_neg,← sub_smul q t f]
    exact hm (q-t) ⟨by linarith [ht.2],by linarith [ht.1,hq.2]⟩)
  have hr := growth3 h₂ hd (sub_nonneg.mpr hq.2) (by
    intro t ht
    simp only [zero_smul,add_zero,add_assoc,← add_smul]
    exact hm (q+t) ⟨by linarith [ht.1,hq.1],by linarith [ht.2]⟩)
  simp only [smul_neg,add_neg_cancel_right] at hl
  rw [add_assoc,← add_smul,add_sub_cancel,one_smul] at hr
  linarith

end Oda.Parity.Wall

