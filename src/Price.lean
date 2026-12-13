import Band

/-! Dual prices for the middle of a width-two band. Balanced prices
equalize the maxima at the two extremes. Either a middle vertex wins,
or a genuine upward step at a maximizing base vertex gives a node. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Band
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} [Nonempty V]
  {S : Smooth V I} {j : I} {z : L4} (H : S.Band z j)
include H

theorem extreme {u : R4 →ₗ[ℝ] ℝ} {v w : V}
    (hv : S.level j v = 0) (hw : S.level j w = 2)
    (h₀ : width (Y (V := V) z) u = u (Y z v))
    (h₂ : width (Y (V := V) z) u = u (Y z w)) :
    ∃ a : S.Nodes j, width (Y (V := V) z) u = u (S.center z j a) := by
  have he := congrFun (coord_agree (S.chart z) h₀ h₂) j
  have hne : S.row j w ≠ S.height j :=
    fun h => by have := (S.level_zero j w).mpr h; omega
  have hu : u (embed (S.step v j)) = 0 := by
    have h₁ : S.step w j = 0 := if_neg hne
    simpa [coord,h₁] using he
  have ha := (S.level_zero j v).mp hv
  obtain ⟨b,k,hk,hb⟩ := S.edge_exists v j ha
  have hb' : S.level j b = k := by
    have hs : S.row j (S.step v j) = -1 := by
      rw [step,if_pos ha,S.dual _ _ ha]
    rw [level,hb,map_add,map_zsmul,hs,zsmul_eq_mul,Int.cast_id,ha]
    ring
  have hk' := H.bound b
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · let a : S.Nodes j := ⟨b,Or.inl hb'⟩
    refine ⟨a,?_⟩
    rw [S.middle a z hb']
    change _ = u (Y z b)
    rw [advance_Y hb,hu,mul_zero,add_zero]
    exact h₀
  · let a : S.Nodes j := ⟨v,Or.inr ⟨hv,b,hb⟩⟩
    refine ⟨a,?_⟩
    change _ = u (Y z v + (2:ℝ) • embed (S.step v j))
    rw [map_add,map_smul,hu,smul_zero,add_zero]
    exact h₀

theorem maximize (u : R4 →ₗ[ℝ] ℝ) :
    ∃ (c : ℝ) (a : S.Nodes j),
      width (Y (V := V) z) (u + c • S.normal j) = u (S.center z j a) := by
  classical
  let F := fun t => Finset.univ.filter (fun v => S.level j v = t)
  have hv : (F 0).Nonempty := ⟨S.base j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(S.level_zero _ _).mpr (S.at_base j)⟩⟩
  obtain ⟨t,ht⟩ := H.high
  have hw : (F 2).Nonempty := ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image (F 0) (fun v => u (Y z v)) hv
  obtain ⟨w,hw,hmin⟩ := Finset.exists_max_image (F 2) (fun v => u (Y z v)) hw
  have hx := (Finset.mem_filter.mp hv).2
  have hy := (Finset.mem_filter.mp hw).2
  let c := (u (Y z w) - u (Y z v)) / 4
  let U := u + c • S.normal j
  have eval (a : V) :
      U (Y z a) = u (Y z a) + c * (2 - 2*(S.level j a:ℝ)) := by
    simp [U,H.level_eval]
  have he : U (Y z v) = U (Y z w) := by
    rw [eval,eval,hx,hy]
    unfold c
    push_cast
    ring
  have hnode (a : S.Nodes j) : U (S.center z j a) = u (S.center z j a) := by
    simp [U,H.node_zero]
  obtain ⟨a,ha⟩ := width_at (Y (V := V) z) U
  refine ⟨c,?_⟩
  by_cases hm : S.level j a = 1
  · let b : S.Nodes j := ⟨a,Or.inl hm⟩
    exact ⟨b,ha.symm.trans ((congrArg U (S.middle b z hm).symm).trans (hnode b))⟩
  have hu : width (Y (V := V) z) U = U (Y z v) := by
    apply le_antisymm _ (width_le _ _ _)
    rw [← ha]
    have hl := S.level_nonneg j a
    have hh := H.bound a
    rcases (show S.level j a = 0 ∨ S.level j a = 2 by omega) with ho|ho
    · rw [eval,eval,ho,hx]
      exact add_le_add_left (hmax a (by simp [F,ho])) _
    · rw [he,eval,eval,ho,hy]
      exact add_le_add_left (hmin a (by simp [F,ho])) _
  obtain ⟨b,hb⟩ := H.extreme hx hy hu (hu.trans he)
  exact ⟨b,hb.trans (hnode b)⟩

theorem exists_price [Fintype (S.Nodes j)] [Nonempty (S.Nodes j)] (u : R4 →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, width (Y (V := V) z) (u + c • S.normal j) = width (S.center z j) u := by
  obtain ⟨c,a,ha⟩ := H.maximize u
  refine ⟨c,le_antisymm (ha.le.trans (width_le _ _ _)) ?_⟩
  obtain ⟨b,hb⟩ := width_at (S.center z j) u
  rw [← hb]
  simpa [H.node_zero] using S.node_le b z (u + c • S.normal j)

end Oda.Concrete.Smooth.Band

