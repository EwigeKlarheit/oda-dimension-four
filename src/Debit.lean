import Ticket

/-! A short alternative to classifying all singular slope-one patterns.
Under a strictly sub-3/2 charge, the positive budget forces total positive
integral cost four. Reducing the lift by one then forces 3 ∣ 1. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I : Type*} [Fintype I] {d a r : I → ℤ} {u v : I → ℝ} {x y : ℝ}

theorem positive_ticket (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, -1 ≤ r i) (hy : 0 ≤ y)
    (he : ∀ i, v i = u i + x*(a i:ℝ) + y*(r i:ℝ)) :
    ∃ w, (∀ i, 0 ≤ w i) ∧
      value d v = value d w + (x-y)*(pos d a:ℝ) ∧ (∀ i, a i = 0 → w i = v i) := by
  let w := fun i => v i - (x-y) * ((max (a i) 0:ℤ):ℝ)
  refine ⟨w,?_,?_,?_⟩
  · intro i
    rcases le_total (a i) 0 with h|h
    · dsimp only [w]; rw [max_eq_right h]; simpa using hv i
    dsimp only [w]
    rw [max_eq_left h,he]
    rcases h.eq_or_lt with hh|hh
    · rw [← hh,Int.cast_zero]
      simpa [he,← hh] using hv i
    have hl : (0:ℝ) ≤ (a i:ℝ) + r i := by
      exact_mod_cast (show 0 ≤ a i + r i by have := hr i; omega)
    nlinarith [hu i]
  · rw [value,value,pos,Int.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,Int.cast_mul]
    ring
  · intro i hi
    simp [w,hi]

theorem normalized_debit (hd : ∀ i, 2 ≤ d i)
    (hb : ∀ i, 3 ≤ d i ∨ a i = 0 ∧ r i = 0)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, -1 ≤ r i) (hx : 0 < x) (hy : 0 ≤ y) (hy' : y < x)
    (he : ∀ i, v i = u i + x*(a i:ℝ) + y*(r i:ℝ))
    (ha : ∑ i, d i*a i = 1) (hz : ∑ i, d i*r i = 0) :
    3*x ≤ 2*value d u := by
  by_contra! hs
  have hval := velocity he ha hz
  have hmin (i) (h : a i + r i < 0) : r i < 0 ∧ a i ≤ 0 ∧ 2*y < x := by
    have h₃ := ticket3 hd hu (i := i) (by have := hb i; omega)
    have h₄ := hv i
    rw [he] at h₄
    have hs' : (a i:ℝ) + r i ≤ -1 := by exact_mod_cast (show a i + r i ≤ -1 by omega)
    have hr' : (-1:ℝ) ≤ r i := by exact_mod_cast hr i
    have h₆ : r i < 0 := by
      by_contra! h₆
      have hr₀ : (0:ℝ) ≤ r i := by exact_mod_cast h₆
      nlinarith [mul_le_mul_of_nonneg_left hs' hx.le,
        mul_nonneg (sub_nonneg.mpr hy'.le) hr₀]
    refine ⟨h₆,by have := hr i; omega,?_⟩
    have hr₁ : (r i:ℝ) = -1 := by exact_mod_cast (show r i = -1 by have := hr i; omega)
    rw [hr₁] at h₄ hs'
    nlinarith
  have hk : 2*y < x := by
    let b := fun i => a i + r i
    have hb' : ∑ i, d i*b i = 1 := by
      simp only [b,mul_add,Finset.sum_add_distrib,ha,hz,add_zero]
    have hn := lower2 (fun i => Or.inr (hd i)) hb'
    by_contra! h
    have h₀ (i) : 0 ≤ b i := le_of_not_gt (fun h' => h.not_gt (hmin i h').2.2)
    have h₁ : neg d b = 0 := Finset.sum_eq_zero (fun i _ => by simp [h₀ i])
    omega
  obtain ⟨w,hw,heq,heq'⟩ := positive_ticket (d := d) hu hv hr hy he
  have hw' : 0 ≤ value d w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega)) (hw i)
  have hn := debt3 hd (fun i => (hb i).imp_right And.left) ha
  have hb' := balance d a
  have hp : pos d a = 4 := by
    by_contra! h
    have hp' : (5:ℝ) ≤ pos d a := by exact_mod_cast (show 5 ≤ pos d a by omega)
    nlinarith
  rw [hp] at heq
  norm_num at heq
  have ht : 3*x < 8*y := by linarith
  have he₀ (i) (hi : 4 ≤ d i) : a i + r i = 0 := by
    have hi' : (4:ℝ) ≤ d i := by exact_mod_cast hi
    have ha₀ : 0 ≤ a i := le_of_not_gt (fun h => by
      have := single_neg hd a h; omega)
    have hr₀ : 0 ≤ a i + r i := by
      by_contra! h
      have h₀ := hmin i h
      have h₁ : a i = 0 := by omega
      have h₂ : r i = -1 := by have := hr i; omega
      have h₃ := hv i
      rw [he,h₁,h₂] at h₃
      norm_num at h₃
      nlinarith [ticket hd hu i]
    by_contra! h
    have hl : (1:ℝ) ≤ (a i:ℝ) + r i := by exact_mod_cast (show 1 ≤ a i + r i by omega)
    rcases ha₀.eq_or_lt with hea|hpa
    · have h₀ := heq' i hea.symm
      rw [he,← hea,Int.cast_zero] at h₀
      rw [← hea,Int.cast_zero] at hl
      have h₁ : y ≤ w i := by nlinarith [hu i]
      nlinarith [ticket hd hw i]
    have h₁ : (1:ℝ) ≤ a i := by exact_mod_cast (show 1 ≤ a i by omega)
    have h₂ : x ≤ v i := by
      rw [he]
      nlinarith [hu i,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hy'.le),
        mul_le_mul_of_nonneg_left hl hy]
    nlinarith [ticket hd hv i]
  have impossible : (3:ℤ) ∣ ∑ i, d i * (a i + r i) := by
    apply Finset.dvd_sum
    intro i _
    rcases hb i with hh|⟨hh,hh'⟩
    · rcases hh.eq_or_lt with h|h
      · exact dvd_mul_of_dvd_left (dvd_of_eq h) _
      rw [he₀ i (by omega),mul_zero]
      exact dvd_zero _
    simp [hh,hh']
  simp only [mul_add,Finset.sum_add_distrib,ha,hz] at impossible
  omega

theorem lifted_debit (hd : ∀ i, 2 ≤ d i)
    (hb : ∀ i, 3 ≤ d i ∨ a i = 0 ∧ r i = 0)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, -1 ≤ r i) (hx : 0 < x)
    (he : ∀ i, v i = u i + x*(a i:ℝ) + y*(r i:ℝ))
    (ha : ∑ i, d i*a i = 1) (hz : ∑ i, d i*r i = 0) :
    3*x ≤ 2*value d u := by
  let k := ⌊y/x⌋
  let t := y-x*(k:ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (by
    rw [mul_comm]; exact (le_div_iff₀ hx).mp (Int.floor_le _))
  have ht' : t < x := by
    have hs := (div_lt_iff₀ hx).mp (Int.lt_floor_add_one (y/x))
    change y < ((k:ℝ)+1)*x at hs
    unfold t
    linarith
  let b := fun i => a i+k*r i
  have hf : (∑ i, d i*(k*r i)) = k*(∑ i, d i*r i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have hb' : ∑ i, d i*b i = 1 := by
    simp only [b,mul_add,Finset.sum_add_distrib,ha,hf,hz,mul_zero,add_zero]
  refine normalized_debit hd ?_ hu hv hr hx ht ht' ?_ hb' hz
  · intro i
    rcases hb i with h|⟨h,h'⟩
    · exact Or.inl h
    simp [b,h,h']
  intro i
  rw [he]
  dsimp [b,t]
  push_cast
  ring

end Oda.Parity.Wall
