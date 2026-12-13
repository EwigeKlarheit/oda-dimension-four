import Three
import Cover

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] {a b c : M}

omit [Fintype ι] in
/-- The image of a rank-three lattice spans at most three dimensions
over ℝ, even when the image is first defined only additively. -/
theorem image_space (H : Basis3 a b c) (g : M →+ (ι → ℝ)) :
    ∃ W : Submodule ℝ (ι → ℝ), finrank ℝ W ≤ 3 ∧ ∀ x, g x ∈ W := by
  let y : Fin 3 → ι → ℝ := ![g a,g b,g c]
  let W := Submodule.span ℝ (Set.range y)
  have hdim : finrank ℝ W ≤ 3 := by
    simpa using (finrank_range_le_card (R := ℝ) y)
  refine ⟨W,hdim,?_⟩
  intro x
  obtain ⟨u,v,w,rfl⟩ := H.spans x
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
  have hy (i : Fin 3) : y i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  simp only [← Int.cast_smul_eq_zsmul ℝ]
  exact W.add_mem (W.add_mem (W.smul_mem (u:ℝ) (hy 0)) (W.smul_mem (v:ℝ) (hy 1)))
    (W.smul_mem (w:ℝ) (hy 2))

def columns (f : ι → M →+ ℤ) (p : ι → ℝ) : M →+ (ι → ℝ) :=
  AddMonoidHom.mk' (fun x i => √(p i) * (f i x:ℝ)) (by
    intro x y
    funext i
    simp [mul_add])

theorem parseval (f : ι → M →+ ℤ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (x : M) :
    energy (columns f p x) = ∑ i, p i * (f i x:ℝ)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  change (√(p i) * (f i x:ℝ))^2 = _
  rw [mul_pow, Real.sq_sqrt (hp i)]

/-- A lower bound H on the squared dual norm of every odd row, expressed
via the supremum of squared ratios on *lattice* vectors. No attainment
or rationality of the metric is needed. -/
def OddBound (G : Metric M) (z : M) (H : ℝ) : Prop :=
  ∀ f : M →+ ℤ, (∃ k : ℤ, f z = 2*k + 1) →
    ∀ s : ℝ, 0 < s → s < H → ∃ x, 0 < G.g x x ∧ s * G.g x x ≤ (f x:ℝ)^2

theorem bound_at (G : Metric M) (H : Basis3 a b c) {z w : M}
    (f : ι → M →+ ℤ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hE : ∀ x, G.g x x = ∑ i, p i * (f i x:ℝ)^2)
    (hw : ∀ i, f i (z + (2:ℤ) • w) = 0 ∨ f i (z + (2:ℤ) • w) = 1 ∨
      f i (z + (2:ℤ) • w) = -1)
    {s h : ℝ} (hodd : OddBound G z h) (hs : 0 < s) (hsh : s < h) :
    s * G.g (z + (2:ℤ) • w) (z + (2:ℤ) • w) ≤ 3 := by
  let v := z + (2:ℤ) • w
  obtain ⟨W,hr,hW⟩ := image_space H (columns f p)
  have hv : ∀ i, ∃ y : ι → ℝ, y ∈ W ∧ energy y ≤ 1 ∧
      s * (p i * (f i v : ℝ)^2) ≤ (y i)^2 := by
    intro i
    rcases hw i with e | e
    · refine ⟨0,W.zero_mem,by simp [energy],?_⟩
      simp [v,e]
    · have ho : ∃ k : ℤ, f i z = 2*k + 1 := by
        simp only [two_zsmul,map_add] at e
        rcases e with h | h
        · exact ⟨-(f i w),by omega⟩
        · exact ⟨-(f i w)-1,by omega⟩
      obtain ⟨x,hx,hfx⟩ := hodd (f i) ho s hs hsh
      let t := (√(G.g x x))⁻¹
      have ht : t^2 = (G.g x x)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt hx.le]
      refine ⟨t • columns f p x,W.smul_mem _ (hW x),?_,?_⟩
      · rw [energy_smul, ht, parseval f p hp, ← hE, inv_mul_cancel₀ hx.ne']
      · have he : (f i v:ℝ)^2 = 1 := by
          rcases e with e | e <;> simp [v,e]
        rw [he, mul_one, Pi.smul_apply, smul_eq_mul, mul_pow, ht]
        change s * p i ≤ (G.g x x)⁻¹ * (√(p i)*(f i x:ℝ))^2
        rw [mul_pow,Real.sq_sqrt (hp i),← div_eq_inv_mul]
        apply (le_div_iff₀ hx).mpr
        linarith [mul_le_mul_of_nonneg_left hfx (hp i)]
  choose y hy hunit hdiagonal using hv
  have hdiag := diagonal W y hy hunit
  rw [hE, Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => hdiagonal i)).trans
  exact hdiag.trans (by exact_mod_cast hr)

/-- Metric transference in rank three, from the odd dual minimum alone.
In particular the same representative works for every s below h. -/
theorem transference (G : Metric M) (H : Basis3 a b c) (z : M) (h : ℝ)
    (hh : 0 < h) (hodd : OddBound G z h) :
    ∃ w, h * G.g (z + (2:ℤ) • w) (z + (2:ℤ) • w) ≤ 3 := by
  obtain ⟨f,p,w,hp,hE,hw⟩ := decomposition G H z
  refine ⟨w,?_⟩
  let v := z + (2:ℤ) • w
  by_contra! hn
  have hpos : 0 < G.g v v := by
    have hn' : 3 < h * G.g v v := hn
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos hh.le hneg]
  have hlt : 3 / G.g v v < h := (div_lt_iff₀ hpos).mpr hn
  obtain ⟨s,slo,shi⟩ := exists_between hlt
  have hs : 0 < s := (div_pos (by norm_num : (0:ℝ)<3) hpos).trans slo
  exact (not_lt_of_ge (bound_at G H f p hp hE hw hodd hs shi)) ((div_lt_iff₀ hpos).mp slo)

/-- Rank-three lattice conclusion, stated on the actual input group and
inequalities. This uses a supplied metric; it does not assume a reduced
basis or an attained dual supremum. -/
theorem split_three {σ : Type*} (G : Metric M) (H : Basis3 a b c) (z : M)
    (r : σ → M →+ ℝ) (h : σ → ℝ) (hodd : OddBound G z 3)
    (hd : ∀ j, 0 ≤ 2 * h j - r j z)
    (hpolar : ∀ j x, (r j x)^2 ≤ (2 * h j - r j z)^2 * G.g x x) :
    ∃ p q : M, (∀ j, r j p ≤ h j) ∧ (∀ j, r j q ≤ h j) ∧ p + q = z := by
  obtain ⟨w,hw⟩ := transference G H z 3 (by norm_num) hodd
  let v := z + (2:ℤ) • w
  have hcost : G.g v v ≤ 1 := by dsimp [v]; linarith
  have hb (j : σ) : (r j v)^2 ≤ (2 * h j - r j z)^2 := by
    apply (hpolar j v).trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcost (sq_nonneg (2*h j-r j z))
  refine ⟨z+w,-w,?_,?_,add_neg_cancel_right z w⟩
  · intro j
    have ha := le_of_sq_le_sq (hb j) (hd j)
    simp only [v,two_zsmul,map_add] at ha ⊢
    linarith
  · intro j
    have ha := le_of_sq_le_sq (a := -(r j v)) (by rw [neg_sq]; exact hb j) (hd j)
    simp only [v,two_zsmul,map_add,map_neg] at ha ⊢
    linarith

end Oda.Parity.Selling
