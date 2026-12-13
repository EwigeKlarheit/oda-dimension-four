import Exchange

/-! Maximal rays in the adjoint and the chord reduction to its vertices. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

theorem goes {w : R4} (hw : w ≠ 0) : ∃ i, 0 < S.normal i w := by
  classical
  by_contra! h
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  apply hw
  apply S.separates v
  intro i _
  obtain ⟨u,hu⟩ := width_at (Y (V:=V) 0) (-S.normal i)
  have h₀ : (-S.normal i) w ≤ 0 := by
    rw [expand_row (S.chart 0) u _ w]
    exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (coord_nonneg (S.chart 0) hu.symm k) (h k)
  exact le_antisymm (h i) (neg_nonpos.mp h₀)

theorem ray {x w : R4} (hx : S.adj x) (hw : w ≠ 0)
    (ht : ∀ i, S.tight x i → S.normal i w ≤ 0) :
    ∃ (t : ℝ) (j : I), 0 < t ∧ S.adj (x+t • w) ∧
      0 < S.normal j w ∧ S.tight (x+t • w) j := by
  classical
  let T := Finset.univ.filter (fun i => 0 < S.normal i w)
  let q := fun i => ((S.height i:ℝ)-1-S.normal i x)/S.normal i w
  obtain ⟨k,hk⟩ := S.goes hw
  obtain ⟨j,hj,h⟩ := Finset.exists_min_image T q
    (show T.Nonempty from ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩)
  have h₁ := (Finset.mem_filter.mp hj).2
  have h₂ : S.normal j x < (S.height j:ℝ)-1 :=
    (hx j).lt_of_ne (fun he => h₁.not_ge (ht j he))
  have hq : 0 < q j := div_pos (sub_pos.mpr h₂) h₁
  refine ⟨q j,j,hq,?_,h₁,?_⟩
  · intro i
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hi : 0 < S.normal i w
    · have hb := (le_div_iff₀ hi).mp (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hi)
    linarith [hx i]
  unfold tight
  rw [map_add,map_smul,smul_eq_mul,show q j * _ = _ from div_mul_cancel₀ _ h₁.ne']
  ring

theorem chord {x w : R4} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {U : Set R4} (h : Convex ℝ U) (h₁ : x+s • w ∈ U) (h₂ : x+t • (-w) ∈ U) : x ∈ U := by
  have h₀ := add_pos hs ht
  have hp : (t/(s+t)) + s/(s+t) = 1 := by
    rw [←add_div,add_comm t,div_self h₀.ne']
  have hm := h h₁ h₂ (div_pos ht h₀).le (div_pos hs h₀).le hp
  have he : t/(s+t)*s=s/(s+t)*t := by ring
  rw [smul_add,smul_add,smul_neg,smul_neg,smul_smul,smul_smul,
    he,add_add_add_comm,←add_smul,hp,one_smul,add_neg_cancel,add_zero] at hm
  exact hm

theorem adj_cover {U : Set R4} (h : Convex ℝ U) (a b : I)
    (hh : ∀ x, S.adj x → S.corner x → S.tight x a → S.tight x b → x ∈ U)
    (x : R4) (hx : S.adj x) (ha : S.tight x a) (hb : S.tight x b) : x ∈ U := by
  classical
  let T := fun y : R4 => Finset.univ.filter (fun i => ¬ S.tight y i)
  suffices h' : ∀ (n : ℕ) (y : R4), (T y).card = n → S.adj y → S.tight y a → S.tight y b → y ∈ U from
    h' _ x rfl hx ha hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hn hy ha hb
    by_cases hc : S.corner y
    · exact hh y hy hc ha hb
    unfold corner at hc
    push Not at hc
    obtain ⟨w,hw,hw'⟩ := hc
    have step (u : R4) (hu : u ≠ 0) (hf : ∀ i, S.tight y i → S.normal i u = 0) :
        ∃ s : ℝ, 0 < s ∧ y+s • u ∈ U := by
      obtain ⟨s,j,hs,hy',hj,ht⟩ := S.ray hy hu (fun i h => (hf i h).le)
      have keep (i) (he : S.tight y i) : S.tight (y+s • u) i := by
        unfold tight
        rw [map_add,map_smul,hf i he,smul_zero,add_zero]
        exact he
      refine ⟨s,hs,ih _ ?_ _ rfl hy' (keep a ha) (keep b hb)⟩
      rw [←hn]
      apply Finset.card_lt_card
      refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩,?_⟩
      · exact fun he => (Finset.mem_filter.mp hi).2 (keep i he)
      intro hsub
      have hj' : j ∈ T y := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        fun he => hj.ne' (hf j he)⟩
      exact (Finset.mem_filter.mp (hsub hj')).2 ht
    obtain ⟨s,hs,h₁⟩ := step w hw' hw
    obtain ⟨t,ht,h₂⟩ := step (-w) (neg_ne_zero.mpr hw') (fun i hi => by rw [map_neg,hw i hi,neg_zero])
    exact chord hs ht h h₁ h₂

end Oda.Concrete.Smooth
