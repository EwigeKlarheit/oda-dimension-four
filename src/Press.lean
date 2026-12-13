import Junct

/-! The restrictions of the support system to a diagonal plane.  No nonsingularity
or generic-position hypothesis on the resulting planar polygon. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Diagonal
variable {I : Type*}

structure Press (I : Type*) where
  d : I → ℤ
  a : I → ℤ
  b : I → ℤ
  depth : ∀ i, 3 ≤ d i
  parity : ∀ i, ∃ n : ℤ, d i - a i = 2*n
  unit : ∀ i, -1 ≤ b i ∧ b i ≤ 1
  flat : ∀ i, b i = 0 → -3 ≤ a i ∧ a i ≤ 3
  pos : ∃ i, b i = 1
  joint : ∀ t w : ℝ, (∀ i, t*a i+w*b i ≤ d i) → ∀ i j,
    b i = 1 ∨ b i = -1 → t*a i+w*b i = d i → t*a j+w*b j = d j →
    -3 ≤ b i*a j - b j*a i ∧ b i*a j - b j*a i ≤ 3

namespace Press
variable (P : Press I)

def h (i : I) (t : ℝ) : ℝ := P.d i-t*P.a i

def valid (t w : ℝ) := ∀ i, t*P.a i+w*P.b i ≤ P.d i
def wide (t : ℝ) := ∀ i j, P.b i=1 → P.b j= -1 → 0 ≤ P.h i t + P.h j t

theorem squeeze {t x : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hx : -3 ≤ x ∧ x ≤ 3) :
    t*x ≤ 3 := by
  rcases le_total t 0 with h|h
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ x+3 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 h]

theorem vertical {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (j : I) (hb : P.b j=0) :
    t*P.a j ≤ P.d j :=
  le_trans (squeeze ht (by exact_mod_cast P.flat j hb)) (by exact_mod_cast P.depth j)

theorem contact {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hw : P.wide t)
    (i : I) (hi : P.b i = 1 ∨ P.b i = -1)
    (hmin : ∀ j, P.b j=P.b i → P.h i t ≤ P.h j t) :
    P.valid t ((P.b i:ℝ)*P.h i t) := by
  intro j
  rcases show P.b j=0 ∨ P.b j=P.b i ∨ P.b j= -P.b i by have := P.unit j;omega with he|he|he
  · rw [he,Int.cast_zero,mul_zero,add_zero];exact P.vertical ht j he
  · specialize hmin j he
    rw [he]
    rcases hi with hi|hi <;> rw [hi] <;> push_cast <;> unfold h at * <;> linarith
  rcases hi with hi|hi
  · have hj : P.b j= -1 := by omega
    have hm := hw i j hi hj
    rw [hi,hj];push_cast;unfold h at *;linarith
  · have hj : P.b j=1 := by omega
    have hm := hw j i hj hi
    rw [hi,hj];push_cast;unfold h at *;linarith

theorem collision {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) (hw : P.wide t)
    (i j : I) (hi : P.b i=1) (hj : P.b j= -1)
    (he : P.h i t + P.h j t = 0) : False := by
  have hv := P.contact ht hw i (.inl hi) (by
    intro k hk
    have := hw k j (hk.trans hi) hj
    linarith)
  have hJ := P.joint t _ hv i j (.inl hi)
    (by rw [hi]; push_cast;unfold h;ring)
    (by rw [hi,hj];push_cast;unfold h at *;linarith)
  rw [hi,hj] at hJ
  have hA : -3 ≤ P.a i+P.a j ∧ P.a i+P.a j ≤ 3 := by omega
  have hB := squeeze (x:=(P.a i:ℝ)+P.a j) ht (by exact_mod_cast hA)
  have hi' : (3:ℝ) ≤ P.d i := by exact_mod_cast P.depth i
  have hj' : (3:ℝ) ≤ P.d j := by exact_mod_cast P.depth j
  unfold h at he;linarith

/-- The first supporting line crossed when moving from x toward y. -/
theorem crossing (G : Finset I) (d a : I → ℝ) (x y : ℝ) (hxy : x < y)
    (hstart : ∀ i ∈ G, x*a i ≤ d i)
    (hpos : ∀ i ∈ G, 0 < a i → x*a i < d i)
    (hfail : ∃ i ∈ G, d i < y*a i) :
    ∃ t : ℝ, x < t ∧ t < y ∧ (∀ i ∈ G, t*a i ≤ d i) ∧
      ∃ i ∈ G, 0 < a i ∧ t*a i = d i := by
  classical
  obtain ⟨i,hi,hf⟩ := hfail
  let H := G.filter (fun j => 0 < a j)
  have hi' : i ∈ H := Finset.mem_filter.mpr ⟨hi, by nlinarith [hstart i hi]⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image H (fun j => d j / a j) ⟨i,hi'⟩
  obtain ⟨hj',ha⟩ := Finset.mem_filter.mp hj
  have h₁ : x < d j / a j := (lt_div_iff₀ ha).mpr (hpos j hj' ha)
  have h₂ := lt_of_le_of_lt (hm i hi') ((div_lt_iff₀ (Finset.mem_filter.mp hi').2).mpr hf)
  refine ⟨_,h₁,h₂,?_,j,hj',ha,div_mul_cancel₀ _ ha.ne'⟩
  intro k hk
  by_cases h : 0 < a k
  · exact (le_div_iff₀ h).mp (hm k (Finset.mem_filter.mpr ⟨hk,h⟩))
  exact le_trans (mul_le_mul_of_nonpos_right h₁.le (le_of_not_gt h)) (hstart k hk)

theorem wide_all [Fintype I] {t : ℝ} (ht : -1 ≤ t ∧ t ≤ 1) : P.wide t := by
  classical
  intro i j hi hj
  by_contra! hn
  let G := (Finset.univ : Finset (I × I)).filter (fun p => P.b p.1=1 ∧ P.b p.2= -1)
  let d (p : I × I) : ℝ := (P.d p.1:ℝ)+P.d p.2
  let a (p : I × I) : ℝ := t*((P.a p.1:ℝ)+P.a p.2)
  have hs (p : I × I) (_ : p ∈ G) : 0 * a p < d p := by
    have h₁ : (3:ℝ) ≤ P.d p.1 := by exact_mod_cast P.depth p.1
    have h₂ : (3:ℝ) ≤ P.d p.2 := by exact_mod_cast P.depth p.2
    unfold d;linarith
  obtain ⟨s,hs₁,hs₂,hgood,⟨k,l⟩,hk,_,he⟩ := crossing G d a 0 1 zero_lt_one
    (fun p hp => (hs p hp).le) (fun p hp _ => hs p hp)
    ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,
      by change (P.d i:ℝ)+P.d j < 1*(t*((P.a i:ℝ)+P.a j));unfold h at hn;linarith⟩
  have hw : P.wide (s*t) := by
    intro x y hx hy
    have hu := hgood (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy⟩)
    simp only [a,d] at hu;unfold h;linarith
  have hst : -1 ≤ s*t ∧ s*t ≤ 1 := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ht.1 hs₁.le]
    · nlinarith [mul_le_mul_of_nonneg_left ht.2 hs₁.le]
  obtain ⟨h₃,h₄⟩ := (Finset.mem_filter.mp hk).2
  apply P.collision hst hw k l h₃ h₄
  simp only [a,d] at he;unfold h;linarith

end Press
end Oda.Diagonal
