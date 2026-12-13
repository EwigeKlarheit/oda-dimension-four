import Cuts

/-! Global cut completeness by geometric descent on active rows.
A ray may cross several cuts. Any one crossing is sufficient, since the
entire cutting section already lies in the lattice hull. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

theorem hit_cut {y u : R4} {s : ℝ} (hy : S.adj y) (hc : S.cuts y) (hn : y ∉ S.core)
    (hs : 0 < s) (hy' : S.adj (y+s • u)) (hn' : ¬S.cuts (y+s • u)) :
    ∃ t : ℝ, 0 < t ∧ y+t • u ∈ S.core := by
  unfold cuts at hn'
  push Not at hn'
  obtain ⟨x,hx,B,C,hfail⟩ := hn'
  have h₁ : 1 < B.cut y := (hc hx B C).lt_of_ne (fun he => hn (C.section_core hx hy he.symm))
  let r := ∑ i,S.normal (B.b i) u
  rw [B.ray_cut] at hfail
  change B.cut y - s*r < 1 at hfail
  have h₂ : 0 < r := by by_contra! h';linarith [mul_nonpos_of_nonneg_of_nonpos hs.le h']
  let t := (B.cut y - 1)/r
  have ht : 0 < t := div_pos (sub_pos.mpr h₁) h₂
  have h₃ : t ≤ s := (div_le_iff₀ h₂).mpr (by linarith)
  have he : B.cut (y+t • u) = 1 := by
    rw [B.ray_cut]
    change B.cut y - (B.cut y - 1)/r * r = 1
    rw [div_mul_cancel₀ _ h₂.ne']; ring
  refine ⟨t,ht,C.section_core hx ?_ he⟩
  intro i
  rw [map_add,map_smul,smul_eq_mul]
  by_cases h : S.normal i u ≤ 0
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le h)).trans (hy i)
  have h₄ := hy' i
  rw [map_add,map_smul,smul_eq_mul] at h₄
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ (le_of_not_ge h))).trans h₄

theorem cuts_complete (y : R4) : y ∈ S.core ↔ S.adj y ∧ S.cuts y := by
  classical
  refine ⟨S.core_kept,?_⟩
  let T := fun z : R4 => Finset.univ.filter (fun i => ¬ S.tight z i)
  suffices h' : ∀ (n : ℕ) (z : R4), (T z).card = n → S.adj z ∧ S.cuts z → z ∈ S.core from
    h' _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro z hz ⟨ha,hc⟩
    by_contra hn
    by_cases he : S.corner z
    · have hle : ¬∃ v : L4,embed v = z := by
        rintro ⟨v,rfl⟩; exact hn (subset_convexHull ℝ _ ⟨v,ha,rfl⟩)
      obtain ⟨B⟩ := S.frame he
      obtain ⟨C⟩ := B.classify ha hle
      have hh := hc ha B C
      rw [B.at_apex] at hh
      norm_num at hh
    unfold corner at he
    push Not at he
    obtain ⟨w,hw,hw'⟩ := he
    have step (u : R4) (hu : u ≠ 0) (hf : ∀ i, S.tight z i → S.normal i u = 0) :
        ∃ s : ℝ, 0 < s ∧ z+s • u ∈ S.core := by
      obtain ⟨s,j,hs,hy',hj,ht⟩ := S.ray ha hu (fun i h => (hf i h).le)
      by_cases hq : S.cuts (z+s • u)
      · refine ⟨s,hs,ih _ ?_ _ rfl ⟨hy',hq⟩⟩
        rw [←hz]
        apply Finset.card_lt_card
        refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩,?_⟩
        · intro hh
          apply (Finset.mem_filter.mp hi).2
          unfold tight
          rw [map_add,map_smul,hf i hh,smul_zero,add_zero]
          exact hh
        intro hsub
        have hj' : j ∈ T z := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          fun hh => hj.ne' (hf j hh)⟩
        exact (Finset.mem_filter.mp (hsub hj')).2 ht
      exact S.hit_cut ha hc hn hs hy' hq
    obtain ⟨s,hs,h₁⟩ := step w hw' hw
    obtain ⟨t,ht,h₂⟩ := step (-w) (neg_ne_zero.mpr hw') (fun i hi => by rw [map_neg,hw i hi,neg_zero])
    exact hn (chord hs ht (convex_convexHull ℝ _) h₁ h₂)

end Oda.Concrete.Smooth
