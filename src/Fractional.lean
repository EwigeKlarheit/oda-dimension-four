import Sums

/-! Unit-adjoint geometry, dimension four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Frame
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {S : Smooth V I} {x : R4} (B : S.Frame x)

/-- The simplex contacts provided by the exceptional half-sum facet. -/
structure Bad where
  e : I
  frac : ¬Whole (S.normal e x)
  value : ∀ i, S.normal e (B.d i) = 1/2
  v : Fin 4 → V
  hit : ∀ i, S.row e (v i) = S.height e
  mark : ∀ i j, S.level (B.b j) (v i) = if j=i then 1 else 0

theorem distinct {e : I} (he : ¬Whole (S.normal e x)) (i : Fin 4) :
    e ≠ B.b i := by
  rintro rfl
  exact he ⟨S.height (B.b i)-1,by push_cast;exact B.tight i⟩

theorem same {p : L4 →+ ℤ} {e : I} (he : extend p = S.normal e)
    {v w : V} (hv : S.row e v = S.height e) (hw : S.row e w = S.height e) :
    B.deficit p v = B.deficit p w := by
  have hc : cost x p v = cost x p w := by
    rw [cost,cost,he,map_sub,map_sub,S.row_on,S.row_on,hv,hw]
  linarith [B.cost_add p v,B.cost_add p w]

theorem below [Fintype I] {p : L4 →+ ℤ} {e : I} {v : V} (hp : ¬Whole (extend p x))
    (h : ∀ i, 0 ≤ extend p (B.d i)) (he : extend p = S.normal e)
    (hv : S.row e v = S.height e) (i : Fin 4) : extend p (B.d i) ≤ B.deficit p v := by
  obtain ⟨w,hw,hi⟩ := S.separate_rows e (B.b i) (B.distinct (by rw [← he]; exact hp) i)
  rw [B.same he hv hw]
  exact B.single h w i hi

theorem unit {a : ℝ} {e : I} {v : V} (hv : S.row e v = S.height e)
    (he : ∀ i, S.normal e (B.d i) = a) (ha : 0 ≤ a) (ha' : a < 1) : a ≤ 1/2 := by
  let w := embed (S.step v e)
  let k : ℤ := ∑ i, S.row (B.b i) (S.step v e)
  have h₀ : (k:ℝ) = ∑ i, S.normal (B.b i) w := by
    dsimp [k,w,normal]; rw [Int.cast_sum]; simp only [extend_at]
  have h₁ : (-1:ℝ) = a * k := by
    rw [h₀,Finset.mul_sum,← S.at_step v e hv]
    rw [B.expand _ (embed (S.step v e))]
    simp_rw [he]; rfl
  have h₂ : (k:ℝ) < -1 := by nlinarith
  have h₃ : k < -1 := by exact_mod_cast h₂
  have h₄ : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
  nlinarith

theorem both [Fintype I] (hx : S.adj x) {p : L4 →+ ℤ} (hp : ¬Whole (extend p x))
    (h : ∀ i, 0 ≤ extend p (B.d i) ∧ extend p (B.d i) < 1) :
    ∃ e, extend p = S.normal e ∧ (∀ i, extend p (B.d i) = 1/2) ∧
      (∀ v : V, S.row e v = S.height e → B.deficit p v = 1/2) := by
  obtain ⟨v,w,e,e',he,hv,he',hw,hs⟩ := B.facets hx hp h
  have hy (i) : extend p (B.d i) = B.deficit p v := by
    have h₁ := B.below hp (fun i => (h i).1) he hv i
    have h₂ := B.below (B.conjugate_fract hp)
      (fun i => by rw [B.comp]; exact sub_nonneg.mpr (h i).2.le) he' hw i
    rw [B.comp] at h₂
    linarith
  have hz (i) : extend (B.conjugate p) (B.d i) = 1 - B.deficit p v := by rw [B.comp,hy]
  have h₁ := B.unit hv (fun i => by rw [←he,hy]) (show 0 ≤ B.deficit p v by
    rw [←hy 0];exact (h 0).1) (by rw [←hy 0]; exact (h 0).2)
  have hpos : 0 < B.deficit p v := by
    by_contra! hneg
    have h₀ (i) : extend p (B.d i) = 0 := le_antisymm ((hy i).trans_le hneg) (h i).1
    apply hp
    exact ⟨0,by rw [B.expand _ x];simp [h₀]⟩
  have h₂ := B.unit hw (fun i => by rw [←he',hz]) (show 0 ≤ 1-B.deficit p v by linarith)
    (by linarith)
  have h₆ : B.deficit p v = 1/2 := by linarith
  exact ⟨e,he,fun i => (hy i).trans h₆,fun u hu => (B.same he hu hv).trans h₆⟩

theorem half [Fintype I] (hx : S.adj x) (p : L4 →+ ℤ) (hp : ¬Whole (extend p x))
    (i : Fin 4) : ∃ k : ℤ, extend p (B.d i) = (k:ℝ)+1/2 := by
  obtain ⟨_,_,ha,_⟩ := B.both hx (B.residue_fract hp) (B.bounds p)
  have := ha i
  rw [residue,map_sub,LinearMap.sub_apply,B.at_d] at this
  exact ⟨B.digit p i,by linarith⟩

theorem bad [Fintype I] (hx : S.adj x) (p : L4 →+ ℤ) (hp : ¬Whole (extend p x)) :
    Nonempty B.Bad := by
  classical
  obtain ⟨e,he,ha,hs⟩ := B.both hx (B.residue_fract hp) (B.bounds p)
  have hn : ¬Whole (S.normal e x) := by rw [←he]; exact B.residue_fract hp
  choose v hv hm using fun i => S.separate_rows e (B.b i) (B.distinct hn i)
  refine ⟨e,hn,fun i => by rw [←he,ha],v,hv,?_⟩
  intro i j
  have hh := hs (v i) (hv i)
  unfold deficit at hh
  simp_rw [ha,← Finset.mul_sum] at hh
  have ht : (∑ k, S.level (B.b k) (v i) : ℤ) = 1 := by
    have : (∑ k, (S.level (B.b k) (v i) : ℝ)) = 1 := by linarith
    exact_mod_cast this
  let f := fun k => S.level (B.b k) (v i)
  have hp' (k) : 0 ≤ f k := sub_nonneg.mpr (S.on_vertex _ _)
  have h₁ := Finset.sum_erase_add _ f (Finset.mem_univ i)
  have h₂ := Finset.sum_nonneg (s := Finset.univ.erase i) (fun k _ => hp' k)
  have h₃ : 1 ≤ f i := hm i
  change ∑ k, f k = 1 at ht
  change f j = _
  split
  · rename_i h; subst j; omega
  rename_i h
  have := Finset.single_le_sum (f := f) (fun k _ => hp' k)
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
  have := hp' j
  omega

end Oda.Concrete.Smooth.Frame
