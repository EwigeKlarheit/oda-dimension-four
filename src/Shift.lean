import Quadrature

noncomputable section
set_option autoImplicit false
namespace Oda.Parity

def step (t : ℝ) : ℝ := 1 - (t - (⌊t⌋ : ℝ))
def rounded (t x : ℝ) : ℝ := (⌊t+x⌋ : ℝ)
def edge (q : ℤ) (a b x : ℝ) : ℝ := q + 2 * (rounded a x - rounded b x)

theorem step_range (t : ℝ) : 0 ≤ step t ∧ step t ≤ 1 := by
  unfold step
  constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

theorem rounded_repr (t x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    rounded t x = (⌊t⌋ : ℝ) + 1 - cut (step t) x := by
  by_cases hc : x < step t
  · rw [cut, if_pos hc, add_sub_cancel_right]
    unfold step at hc
    have he : ⌊t+x⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith [Int.floor_le t], by linarith⟩
    rw [rounded, he]
  · rw [cut, if_neg hc, sub_zero]
    unfold step at hc
    have he : ⌊t+x⌋ = ⌊t⌋ + 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one t]⟩
    rw [rounded, he]
    push_cast
    rfl

variable {S : Finset ℝ} {F : Avg}

theorem Exact.const (h : Exact S 0 1 F) (c : ℝ) : F (fun _ => c) = c := by
  rw [h.mass, sub_zero, one_mul]

theorem Exact.mean_floor (h : Exact S 0 1 F) (t : ℝ) (ht : step t ∈ S) :
    F (rounded t) = t := by
  rw [h.congr (g := fun x => (⌊t⌋ : ℝ) + 1 - cut (step t) x) (rounded_repr t)]
  rw [avg_sub F (fun _ => (⌊t⌋ : ℝ) + 1) (cut (step t)), h.const, h.tails (step t) ht]
  unfold step
  ring

/-- Oddness and a *common* shift make the rounded edge exactly a sign,
including the two deterministic endpoints. -/
theorem edge_sign (q : ℤ) (a b l x : ℝ) (ho : ∃ k : ℤ, q = 2*k + 1)
    (hl : l = (q : ℝ) + 2 * (a-b)) (hl₀ : -1 ≤ l) (hl₁ : l ≤ 1) :
    edge q a b x = -1 ∨ edge q a b x = 1 := by
  have h₀ : (-3:ℝ) < (q : ℝ) + 2 * ((⌊a+x⌋:ℝ) - (⌊b+x⌋:ℝ)) := by
    linarith [Int.lt_floor_add_one (a+x), Int.floor_le (b+x)]
  have h₁ : (q : ℝ) + 2 * ((⌊a+x⌋:ℝ) - (⌊b+x⌋:ℝ)) < 3 := by
    linarith [Int.lt_floor_add_one (b+x), Int.floor_le (a+x)]
  have hi : (-3:ℤ) < q + 2*(⌊a+x⌋-⌊b+x⌋) := by exact_mod_cast h₀
  have hj : q + 2*(⌊a+x⌋-⌊b+x⌋) < 3 := by exact_mod_cast h₁
  obtain ⟨k,hk⟩ := ho
  have hz : q + 2*(⌊a+x⌋-⌊b+x⌋) = -1 ∨ q + 2*(⌊a+x⌋-⌊b+x⌋) = 1 := by omega
  unfold edge rounded
  rcases hz with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

theorem Exact.variance (h : Exact S 0 1 F) (q : ℤ) (a b l : ℝ)
    (ha : step a ∈ S) (hb : step b ∈ S) (ho : ∃ k : ℤ, q = 2*k + 1)
    (hl : l = (q : ℝ) + 2 * (a-b)) (hl₀ : -1 ≤ l) (hl₁ : l ≤ 1) :
    F (fun x => (edge q a b x - l)^2) = 1 - l^2 := by
  have hmean : F (edge q a b) = l := by
    unfold edge
    rw [avg_add F (fun _ => (q:ℝ)) (fun x => 2 * (rounded a x - rounded b x)),
      h.const, avg_scale F 2 (fun x => rounded a x - rounded b x),
      avg_sub F (rounded a) (rounded b), h.mean_floor a ha, h.mean_floor b hb, hl]
  have hp : ∀ x, 0 ≤ x → x < 1 →
      (edge q a b x - l)^2 = (1 + l^2) - (2*l) * edge q a b x := by
    intro x _ _
    rcases edge_sign q a b l x ho hl hl₀ hl₁ with h' | h' <;> rw [h'] <;> ring
  rw [h.congr hp, avg_sub F (fun _ => 1 + l^2) (fun x => (2*l) * edge q a b x),
    h.const, avg_scale F (2*l) (edge q a b), hmean]
  ring

/-- One shift realizes the expected bound simultaneously, without expecting
the individual edges to be independent. -/
theorem shift_exists {ι : Type*} [Fintype ι] (q : ι → ℤ) (a b l c : ι → ℝ)
    (ho : ∀ i, ∃ k : ℤ, q i = 2*k + 1)
    (hl : ∀ i, l i = (q i : ℝ) + 2 * (a i-b i))
    (hbound : ∀ i, -1 ≤ l i ∧ l i ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧
      (∑ i, c i * (edge (q i) (a i) (b i) x - l i)^2) ≤ ∑ i, c i * (1-(l i)^2) := by
  classical
  let S := Finset.univ.image (fun i => step (a i)) ∪ Finset.univ.image (fun i => step (b i))
  have hS : ∀ t ∈ S, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact step_range _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact step_range _
  obtain ⟨F,hF⟩ := quadrature S 0 1 zero_le_one hS
  let f (i : ι) (x : ℝ) := c i * (edge (q i) (a i) (b i) x - l i)^2
  have hf (i : ι) : F (f i) = c i * (1-(l i)^2) := by
    have ha : step (a i) ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hb : step (b i) ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    unfold f
    rw [avg_scale F (c i) (fun x => (edge (q i) (a i) (b i) x - l i)^2),
      hF.variance (q i) (a i) (b i) (l i) ha hb (ho i) (hl i) (hbound i).1 (hbound i).2]
  obtain ⟨x,hx,hx',hc⟩ := hF.sample (fun x => ∑ i, f i x)
  rw [avg_sum Finset.univ f] at hc
  simp only [hf] at hc
  exact ⟨x,hx,hx',hc⟩

end Oda.Parity
