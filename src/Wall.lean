import TriPoly

/-! Adjacent odd slopes in the support function of a smooth fan.
Ray coordinates are indexed by the union of all rays. A ray absent
from a cone simply has coefficient zero. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I : Type*} [Fintype I] {d : I → ℤ} {a b : I → ℤ}
  {u v w : I → ℝ} {x y : ℝ}

def value (d : I → ℤ) (u : I → ℝ) : ℝ := ∑ i, (d i:ℝ) * u i
def pos (d a : I → ℤ) : ℤ := ∑ i, d i * max (a i) 0
def neg (d a : I → ℤ) : ℤ := ∑ i, d i * max (-a i) 0

theorem balance (d a : I → ℤ) : pos d a - neg d a = ∑ i, d i*a i := by
  rw [pos,neg,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,show max (a i) 0 - max (-a i) 0 = a i by omega]

theorem large_sum (S : Finset I) {c : I → ℤ} (hc : ∀ i, 0 ≤ c i ∧ (c i = 0 ∨ 4 ≤ c i)) :
    (∑ i ∈ S, c i) = 0 ∨ 4 ≤ ∑ i ∈ S, c i := by
  by_cases he : ∀ i ∈ S, c i = 0
  · exact Or.inl (Finset.sum_eq_zero he)
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  exact Or.inr (((hc i).2.resolve_left hn).trans
    (Finset.single_le_sum (fun j _ => (hc j).1) hi))

theorem big_mul (e t : ℤ) (he : 4 ≤ e) :
    0 ≤ e * max t 0 ∧ (e * max t 0 = 0 ∨ 4 ≤ e * max t 0) := by
  rcases le_or_gt t 0 with h|h
  · simp [max_eq_right h]
  · have hl : 4 ≤ e * max t 0 := he.trans (le_mul_of_one_le_right
      (by omega) (by omega))
    exact ⟨by omega, Or.inr hl⟩

theorem large_neg (hd : ∀ i, 4 ≤ d i)
    (h : 0 < ∑ i, d i * a i) (h' : ∑ i, d i * a i < 4) : 4 ≤ neg d a := by
  have h₁ : pos d a = 0 ∨ 4 ≤ pos d a :=
    large_sum _ (c := fun i => d i * max (a i) 0) (fun i => big_mul _ _ (hd i))
  have h₂ : neg d a = 0 ∨ 4 ≤ neg d a :=
    large_sum _ (c := fun i => d i * max (-a i) 0) (fun i => big_mul _ _ (hd i))
  have h₃ := balance d a
  omega

/-- If the decreasing costs at slopes 1 and 3 are both 4,
a ray decreasing on the latter cannot have increased on the former.
Indeed its cost is four, but an increasing total five cannot include four. -/
theorem disjoint (hd : ∀ i, 4 ≤ d i) (hp : pos d a = 5) (hn : neg d b = 4)
    (i : I) (hi : b i < 0) : a i ≤ 0 := by
  classical
  have hB : d i * max (-b i) 0 ≤ neg d b :=
    Finset.single_le_sum (f := fun j => d j * max (-b j) 0)
      (fun j _ => (big_mul _ _ (hd j)).1) (Finset.mem_univ i)
  have he : d i = 4 := by
    have he' := le_mul_of_one_le_right (a := d i) (b := max (-b i) 0)
      (by have := hd i; omega) (by omega)
    have := hd i
    omega
  let c := fun i => d i * max (a i) 0
  have ha : (∑ j ∈ Finset.univ.erase i, c j) + c i = 5 :=
    (Finset.sum_erase_add _ c (Finset.mem_univ i)).trans hp
  have hr := large_sum (Finset.univ.erase i) (c := c)
    (fun j => big_mul _ _ (hd j))
  have hc : c i = 4 * max (a i) 0 := by simp [c,he]
  omega


theorem charge_point {u v x : ℝ} {a : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : v = u + x*(a:ℝ)) :
    x * ((max (-a) 0:ℤ):ℝ) ≤ u := by
  by_cases h : a ≤ 0
  · rw [max_eq_left (by omega),Int.cast_neg]
    linarith
  · simpa [max_eq_right (show -a ≤ 0 by omega)] using hu

theorem charge (hd : ∀ i, 4 ≤ d i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, v i = u i+x*(a i:ℝ)) : x*(neg d a:ℝ) ≤ value d u := by
  rw [neg,Int.cast_sum,Finset.mul_sum,value]
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (charge_point (hu i) (hv i) (he i))
    (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega))

theorem combined (hd : ∀ i, 4 ≤ d i) (hp : pos d a = 5) (hn : neg d b = 4)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, v i = u i+x*(a i:ℝ))
    (he' : ∀ i, w i = v i+y*(b i:ℝ)) :
    x*(neg d a:ℝ) + y*(neg d b:ℝ) ≤ value d u := by
  rw [neg,neg,Int.cast_sum,Int.cast_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,value]
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul,Int.cast_mul,mul_left_comm x,mul_left_comm y,← mul_add]
  apply mul_le_mul_of_nonneg_left _
    (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega))
  by_cases hb : b i < 0
  · have ht := disjoint hd hp hn i hb
    rw [max_eq_left (show 0 ≤ -a i by omega),Int.cast_neg]
    linarith [charge_point (hv i) (hw i) (he' i),he i]
  · rw [max_eq_right (show -b i ≤ 0 by omega),Int.cast_zero,mul_zero,add_zero]
    exact charge_point (hu i) (hv i) (he i)

def Piece (d : I → ℤ) (u v : I → ℝ) (x : ℝ) (s : ℤ) : Prop :=
  x = 0 ∨ ∃ a : I → ℤ, (∀ i, v i = u i + x*(a i:ℝ)) ∧ (∑ i, d i*a i) = s

theorem value_nonneg (hd : ∀ i, 4 ≤ d i) (hu : ∀ i, 0 ≤ u i) : 0 ≤ value d u :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (by exact_mod_cast (show 0 ≤ d i by have := hd i; omega)) (hu i)

/-- A local budget bound for the total deficit from slope four,
including the case of a missing wall piece. -/
theorem budget (hd : ∀ i, 4 ≤ d i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : value d v = value d u + x)
    (p : Piece d u v x 1) (q : Piece d v w y 3) :
    3*x + y ≤ value d u := by
  have h0 := value_nonneg hd hu
  have h4x : 4*x ≤ value d u := by
    rcases p with rfl|⟨a,ha,hsa⟩
    · linarith
    have hl : (4:ℝ) ≤ neg d a := by
      exact_mod_cast large_neg (a := a) hd (by omega) (by omega)
    nlinarith [charge hd hu hv ha]
  have h4y : 4*y ≤ value d v := by
    rcases q with rfl|⟨b,hb,hsb⟩
    · linarith
    have hl : (4:ℝ) ≤ neg d b := by
      exact_mod_cast large_neg (a := b) hd (by omega) (by omega)
    nlinarith [charge hd hv hw hb]
  rcases p with hp|⟨a,ha,hsa⟩
  · linarith
  rcases q with hq|⟨b,hb,hsb⟩
  · linarith
  have hna := large_neg (a := a) hd (by omega) (by omega)
  have hnb := large_neg (a := b) hd (by omega) (by omega)
  by_cases ha' : neg d a = 4
  · by_cases hb' : neg d b = 4
    · have hp : pos d a = 5 := by have := balance d a; omega
      have hh := combined hd hp hb' hu hv hw ha hb
      rw [ha',hb'] at hh
      norm_num at hh
      linarith
    · have hl : (5:ℝ) ≤ neg d b := by exact_mod_cast (show 5 ≤ neg d b by omega)
      nlinarith [charge hd hv hw hb]
  · have hl : (5:ℝ) ≤ neg d a := by exact_mod_cast (show 5 ≤ neg d a by omega)
    nlinarith [charge hd hu hv ha]

end Oda.Parity.Wall

