import Triangle

/-! A pair of distinct labelled minimum rows on a wide layer defines
an affine plane. In particular an independent homogeneous support on
that plane has at most three members. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

def gate (i : I) : R5 →ₗ[ℝ] ℝ :=
  (S.normal i).comp (LinearMap.snd ℝ ℝ R4) -
    ((S.height i:ℝ)-1) • LinearMap.fst ℝ ℝ R4

def gates (i j : I) := (S.gate i).prod (S.gate j)

def slice2 (i j : I) : Set L4 :=
  {x | Site V 1 x ∧ S.normal i (embed x) = (S.height i:ℝ)-1 ∧
                     S.normal j (embed x) = (S.height j:ℝ)-1}

theorem pivot_off {z : L4} (hd : ∀ i, 2 ≤ S.D z i) (hw : S.wide z)
    (i j : I) (hi : S.D z i = 2) (hj : S.D z j = 2) (hne : i ≠ j) :
    ∃ t : R4, S.normal i t = 0 ∧ S.normal j t ≠ 0 := by
  let v := S.base i
  let s := S.step v i
  have he : S.normal i (embed s) = -1 := S.at_step _ _ (S.at_base i)
  by_contra! h
  let c := -S.row j s
  have hc (x : R4) : S.normal j x = (c:ℝ) * S.normal i x := by
    have hx := h (x + S.normal i x • embed s) (by rw [map_add,map_smul,smul_eq_mul,he]; ring)
    rw [map_add,map_smul,smul_eq_mul] at hx
    have h' : S.normal j (embed s) = -(c:ℝ) := by simp [c,normal,extend_at]
    rw [h'] at hx
    linarith
  have hgi : S.Ground z i := ⟨hd,hi⟩
  have hgj : S.Ground z j := ⟨hd,hj⟩
  have h₁ : S.normal i (Y z v) = 2 := by
    rw [hgi.level_eval,(S.level_zero _ _).mpr (S.at_base i)]; norm_num
  have h₂ : (c:ℝ)*2 ≤ 2 := by
    rw [← h₁,← hc,h₁]
    have := (S.chart z).feasible v j
    rw [hj] at this
    norm_num at this
    exact this
  obtain ⟨w,h₃⟩ := hw i hi
  have h₄ : (c:ℝ)*(2-2*(S.level i w:ℝ)) ≤ 2 := by
    rw [← hgi.level_eval,← hc]
    have := (S.chart z).feasible w j
    rw [hj] at this
    norm_num at this
    exact this
  have h₅ : 0 ≤ c := by
    by_contra! h₅
    have h₆ : (c:ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    have h₇ : (3:ℝ) ≤ S.level i w := by exact_mod_cast h₃
    nlinarith
  have h₆ : c ≤ 1 := by exact_mod_cast (show (c:ℝ) ≤ 1 by linarith)
  rcases (show c=0 ∨ c=1 by omega) with h0|h0
  · have h₇ := hc (embed (S.step (S.base j) j))
    rw [S.at_step _ _ (S.at_base j),h0] at h₇
    norm_num at h₇
  have h₈ : S.normal j (Y z v) = 2 := by rw [hc,h₁,h0]; norm_num
  have h₉ := hgj.level_eval v
  have h₁₀ : S.level j v = 0 := by exact_mod_cast (show (S.level j v:ℝ) = 0 by linarith)
  have h₁₁ : S.normal j (embed s) = 0 := S.off_step _ _ _ ((S.level_zero _ _).mp h₁₀) hne.symm
  rw [hc,h0,he] at h₁₁
  norm_num at h₁₁

theorem onto {z : L4} (hd : ∀ i, 2 ≤ S.D z i) (hw : S.wide z)
    (i j : I) (hi : S.D z i = 2) (hj : S.D z j = 2) (hne : i ≠ j) :
    Function.Surjective (S.gates i j) := by
  obtain ⟨t,ht,hj'⟩ := S.pivot_off hd hw i j hi hj hne
  let s := embed (S.step (S.base i) i)
  have hs : S.normal i s = -1 := S.at_step _ _ (S.at_base i)
  rintro ⟨x,y⟩
  let b := (y+x*S.normal j s)/S.normal j t
  let r := -x • s + b • t
  refine ⟨(0,r),?_⟩
  change (S.normal i r - ((S.height i:ℝ)-1) * 0, S.normal j r - ((S.height j:ℝ)-1) * 0) = _
  rw [mul_zero,mul_zero,sub_zero,sub_zero]
  unfold r
  simp only [map_add,map_smul,smul_eq_mul,hs,ht]
  rw [show b * S.normal j t = _ from div_mul_cancel₀ _ hj']
  apply Prod.ext <;> simp only <;> ring

omit [Fintype I] in
theorem rank_bound {A : Type} [Fintype A] (i j : I)
    (hs : Function.Surjective (S.gates i j)) (a : A → L4)
    (ha : ∀ k, a k ∈ S.slice2 i j)
    (hind : LinearIndependent ℝ (fun k => embed5 (1,a k))) : Fintype.card A ≤ 3 := by
  let F := S.gates i j
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hr
  have h₀ : Module.finrank ℝ R5 = 5 := by
    simp [R5,R4,Module.finrank_prod]
  rw [h₀] at hr
  have h₁ : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [h₁] at hr
  have hk (k) : embed5 (1,a k) ∈ F.ker := by
    rw [LinearMap.mem_ker]
    change (S.normal i (embed (a k)) - ((S.height i:ℝ)-1) * ((1:ℤ):ℝ),
      S.normal j (embed (a k)) - ((S.height j:ℝ)-1) * ((1:ℤ):ℝ)) = 0
    rw [(ha k).2.1,(ha k).2.2]
    simp
  let b := fun k => (⟨_,hk k⟩ : F.ker)
  have hi : LinearIndependent ℝ b := LinearIndependent.of_comp F.ker.subtype hind
  exact hi.fintype_card_le_finrank.trans (by omega)

/- Degree-two normality on any two-row lattice slice. -/
omit [Fintype I] in
theorem polygon {z : L4} (i j : I) (hs : Function.Surjective (S.gates i j)) (x : R4)
    (hx : x ∈ convexHull ℝ (embed '' S.slice2 i j)) (hz : (2:ℝ) • x = embed z) : Split V z := by
  classical
  obtain ⟨A,fintypeA,v,w,hv,hind,hw,hsum,hvec⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hv' : ∀ k, ∃ y ∈ S.slice2 i j, embed y = v k := fun k => hv ⟨k,rfl⟩
  choose y hy hy' using hv'
  let a := fun k => ((1:ℤ),y k)
  have ha : ∀ k, a k ∈ Generators V := fun k => ⟨rfl,(hy k).1⟩
  have he (k) : embed4 (y k) = v k := hy' k
  have hi : LinearIndependent ℝ (fun k => embed5 (a k)) := by
    rw [Fintype.linearIndependent_iff]
    intro u hu k
    have hd : ∑ l, u l = 0 := by
      have hd := congrArg Prod.fst hu
      simpa [embed5,a,Prod.fst_sum] using hd
    have hp : ∑ l, u l • v l = 0 := by
      have hp := congrArg Prod.snd hu
      simpa [embed5,a,he,Prod.snd_sum] using hp
    exact hind.eq_zero_of_sum_eq_zero hd hp k (Finset.mem_univ k)
  have hn := S.rank_bound i j hs y hy hi
  let w' := fun k => 2*w k
  have hv₁ : ∑ k, w' k • embed5 (a k) = embed5 ((2:ℤ),z) := by
    apply Prod.ext
    · simp [embed5,a,w',Prod.fst_sum,← Finset.mul_sum,hsum]
    · simp only [Prod.snd_sum,Prod.smul_snd]
      change (∑ k, (2*w k) • embed4 (y k)) = embed z
      simp_rw [he,mul_smul]
      rw [← Finset.smul_sum,hvec,hz]
  obtain ⟨q,hq⟩ := rational_coefficients _ _ _ hi hv₁
  have hpq (k) : 0 < q k := by
    have h : (0:ℝ) < (q k:ℝ) := by rw [hq]; exact mul_pos (by norm_num) (hw k)
    exact_mod_cast h
  obtain ⟨b,c,hb,_,hc⟩ := common_positive_denominator q hpq
  have heR (k) : (b:ℝ)*w' k = (c k:ℝ) := by rw [← hq]; exact_mod_cast hc k
  apply Triangle.finite hn b (by omega) a c ha
  apply embed5_injective
  rw [map_nsmul,map_sum,← hv₁]
  simp_rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  rw [Finset.smul_sum]
  simp_rw [smul_smul,heR]

end Oda.Concrete.Smooth
