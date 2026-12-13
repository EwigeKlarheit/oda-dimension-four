import Frame

/-! Cost of a nonintegral evaluation at a unit-adjoint point. A value
below two is possible only on an actual facet row. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

def Whole (a : ℝ) := ∃ k : ℤ, a = k

theorem support {x : R4} (hx : S.adj x) (p : L4 →+ ℤ) (hp : ¬Whole (extend p x)) :
    ∃ v : V, 1 < extend p (embed v-x) ∧
      (extend p (embed v-x) < 2 → ∃ i, extend p = S.normal i) := by
  classical
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  obtain ⟨v,hv⟩ := width_at (Y (V := V) 0) (extend p)
  let m := S.speed v p
  have hm (i) : 0 ≤ m i := by
    have hi := coord_nonneg (S.chart 0) hv.symm i
    change 0 ≤ -extend p (embed (S.step v i)) at hi
    rw [← S.speed_eval] at hi
    exact_mod_cast hi
  have expand (w : R4) : extend p w = ∑ i, (m i:ℝ) * S.normal i w := by
    have := expand_row (S.chart 0) v (extend p) w
    simpa only [m,S.speed_eval,coord] using this
  have hne : ∃ i, 0 < m i := by
    by_contra! he
    have h₀ (i) : m i = 0 := le_antisymm (he i) (hm i)
    exact hp ⟨0,by rw [expand]; simp [h₀]⟩
  obtain ⟨i,hi⟩ := hne
  have sumle : ((∑ i, m i : ℤ):ℝ) ≤ extend p (embed v-x) := by
    rw [Int.cast_sum,expand]
    apply Finset.sum_le_sum
    intro j _
    rcases (hm j).eq_or_lt with h|h
    · simp [← h]
    rw [map_sub]
    have ha := S.live v p j h.ne'
    have h₁ : S.normal j (embed v) = S.height j := by rw [normal,extend_at,ha]
    exact le_mul_of_one_le_right (by exact_mod_cast hm j) (by linarith [hx j])
  have hi' : m i ≤ ∑ j, m j :=
    Finset.single_le_sum (f := m) (fun k _ => hm k) (Finset.mem_univ i)
  have hlow : (1:ℝ) ≤ ((∑ i, m i : ℤ):ℝ) := by exact_mod_cast (show 1 ≤ ∑ i, m i by omega)
  refine ⟨v,(hlow.trans sumle).lt_of_ne ?_,?_⟩
  · intro h
    rw [map_sub,extend_at] at h
    exact hp ⟨p v - 1,by push_cast; linarith⟩
  intro hh
  have h₁ : (∑ i,m i) < 2 := by exact_mod_cast sumle.trans_lt hh
  have hie : m i = 1 := by omega
  have h₀ (j) (hji : j ≠ i) : m j = 0 := by
    have h₃ := Finset.sum_erase_add _ m (Finset.mem_univ i)
    have h₄ := Finset.single_le_sum (f := m) (fun k _ => hm k)
      (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    have := hm j
    omega
  refine ⟨i,?_⟩
  apply LinearMap.ext
  intro w
  rw [expand,Finset.sum_eq_single i]
  · simp [hie]
  · intro j _ hj; simp [h₀ j hj]
  simp

omit [Fintype I] in
theorem row_on (i : I) (v : V) : S.normal i (embed v) = (S.row i v:ℝ) := extend_at _ _

theorem separate_rows (i j : I) (hij : i ≠ j) :
    ∃ v : V, S.row i v = S.height i ∧ 1 ≤ S.level j v := by
  obtain ⟨v,hv⟩ := S.touches i
  by_cases h : S.row j v = S.height j
  · obtain ⟨w,k,hk,hw⟩ := S.edge_exists v j h
    have hi : S.row i (S.step v j) = 0 := by rw [step,if_pos h,S.off _ _ _ hv h hij]
    have hj : S.row j (S.step v j) = -1 := by rw [step,if_pos h,S.dual _ _ h]
    refine ⟨w,by rw [hw,map_add,map_zsmul,hi,smul_zero,add_zero,hv],?_⟩
    rw [level,hw,map_add,map_zsmul,hj,zsmul_eq_mul,Int.cast_id,h]
    omega
  exact ⟨v,hv,by unfold level; have := S.on_vertex j v; omega⟩

end Oda.Concrete.Smooth
