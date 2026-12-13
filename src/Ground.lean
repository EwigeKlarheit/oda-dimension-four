import Wide

/-! Price the first section without any width constraint. The upper
edge endpoint may lie arbitrarily high. The balancing price is a finite
maximum of secant slopes from the exposed base point. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} (S : Smooth V I)

structure Ground (z : L4) (j : I) : Prop where
  deep : ∀ i, 2 ≤ S.D z i
  low : S.D z j = 2

def first (j : I) (v : V) : Prop :=
  S.level j v = 1 ∨ S.level j v = 0 ∧
    ∃ (w : V) (k : ℤ), 2 ≤ k ∧ w.val = v.val + k • S.step v j
abbrev First (j : I) := {v : V // S.first j v}
def target (j : I) (v : S.First j) : L4 := v.val.val + S.step v.val j
def Z (z : L4) (j : I) (v : S.First j) : R4 :=
  Y z v.val + (2:ℝ) • embed (S.step v.val j)

theorem at_middle {j : I} (v : S.First j) (z : L4)
    (h : S.level j v.val = 1) : S.Z z j v = Y z v.val := by
  simp [Z,S.no_step j _ h]

theorem at_target {j : I} (v : S.First j) (z : L4) :
    S.Z z j v = embed (S.target j v) + embed (S.target j v) - embed z := by
  simp only [target,Z,Y,doubled,map_add,two_smul]
  abel

theorem Z_le [Nonempty V] {j : I} (v : S.First j) (z : L4) (u : R4 →ₗ[ℝ] ℝ) :
    u (S.Z z j v) ≤ width (Y (V := V) z) u := by
  rcases v.property with h|⟨_,w,k,hk,he⟩
  · rw [S.at_middle v z h]
    exact width_le _ _ _
  have hl := width_le (Y z) u w
  rw [advance_Y he] at hl
  rw [Z,map_add,map_smul,smul_eq_mul]
  rcases le_total 0 (u (embed (S.step v.val j))) with hp|hp
  · have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  linarith [width_le (Y z) u v.val]

theorem Z_max [Nonempty V] {j : I} (v : S.First j) (z : L4) (u : R4 →ₗ[ℝ] ℝ)
    (hu : width (Y (V := V) z) u = u (S.Z z j v)) :
    width (Y (V := V) z) u = u (Y z v.val) := by
  rcases v.property with h|⟨_,w,k,hk,he⟩
  · exact hu.trans (congrArg u (S.at_middle v z h))
  have hl := width_le (Y z) u w
  rw [advance_Y he] at hl
  rw [Z,map_add,map_smul,smul_eq_mul] at hu
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  apply le_antisymm _ (width_le _ _ _)
  by_contra! hx
  nlinarith

theorem Z_odd {j : I} {z : L4} (v : S.First j) (p : L4 →+ ℤ) (hp : ∃ k, p z = 2*k+1) :
    ∃ k : ℤ, extend p (S.Z z j v) = 2*(k:ℝ)+1 := by
  obtain ⟨k,hk⟩ := hp
  refine ⟨p (S.target j v) - k - 1,?_⟩
  rw [S.at_target,map_sub,map_add,extend_at,extend_at,hk]
  push_cast
  ring

namespace Ground
variable {S} {j : I} {z : L4} (H : S.Ground z j)
include H
theorem level_eval (v : V) : S.normal j (Y z v) = 2 - 2*(S.level j v:ℝ) := by
  have hh : (2:ℝ)*(S.height j:ℝ) - (S.row j z:ℝ) = 2 := by
    exact_mod_cast H.low
  simp only [normal,Y,doubled,map_add,map_sub,extend_at,level,Int.cast_sub]
  linarith

theorem Z_zero (v : S.First j) : S.normal j (S.Z z j v) = 0 := by
  rcases v.property with h|⟨h,_⟩
  · rw [S.at_middle v z h,H.level_eval,h]
    norm_num
  rw [Z,map_add,map_smul,smul_eq_mul,H.level_eval,h,
    S.at_step _ j ((S.level_zero j _).mp h)]
  norm_num


variable [Fintype I] [Nonempty V]
omit H in
theorem extreme {u : R4 →ₗ[ℝ] ℝ} {v w : V}
    (hv : S.level j v = 0) (hw : 0 < S.level j w)
    (h₀ : width (Y (V := V) z) u = u (Y z v))
    (h₂ : width (Y (V := V) z) u = u (Y z w)) :
    ∃ a : S.First j, width (Y (V := V) z) u = u (S.Z z j a) := by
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
  rcases (show k=1 ∨ 2≤k by omega) with rfl|hk'
  · let a : S.First j := ⟨b,Or.inl hb'⟩
    refine ⟨a,?_⟩
    rw [S.at_middle a z hb']
    change _ = u (Y z b)
    rw [advance_Y hb,hu,mul_zero,add_zero]
    exact h₀
  · let a : S.First j := ⟨v,Or.inr ⟨hv,b,k,hk',hb⟩⟩
    refine ⟨a,?_⟩
    change _ = u (Y z v + (2:ℝ) • embed (S.step v j))
    rw [map_add,map_smul,hu,smul_zero,add_zero]
    exact h₀


theorem maximize (u : R4 →ₗ[ℝ] ℝ) :
    ∃ (c : ℝ) (a : S.First j),
      width (Y (V := V) z) (u + c • S.normal j) = u (S.Z z j a) := by
  classical
  let F := Finset.univ.filter (fun v => S.level j v = 0)
  let G := Finset.univ.filter (fun v => 0 < S.level j v)
  have hv : F.Nonempty := ⟨S.base j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(S.level_zero _ _).mpr (S.at_base j)⟩⟩
  obtain ⟨t,ht⟩ := S.high z H.deep j H.low
  have hw : G.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image F (fun v => u (Y z v)) hv
  let slope := fun b : V => (u (Y z b) - u (Y z v))/(2*(S.level j b:ℝ))
  obtain ⟨w,hw,hmin⟩ := Finset.exists_max_image G slope hw
  have hx := (Finset.mem_filter.mp hv).2
  have hy := (Finset.mem_filter.mp hw).2
  let c := slope w
  let U := u + c • S.normal j
  have eval (a : V) :
      U (Y z a) = u (Y z a) + c * (2 - 2*(S.level j a:ℝ)) := by
    simp [U,H.level_eval]
  have he : U (Y z v) = U (Y z w) := by
    rw [eval,eval,hx,Int.cast_zero]
    have h₁ : c * (2*(S.level j w:ℝ)) = u (Y z w) - u (Y z v) :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have hnode (a : S.First j) : U (S.Z z j a) = u (S.Z z j a) := by
    simp [U,H.Z_zero]
  have hu : width (Y (V := V) z) U = U (Y z v) := by
    apply le_antisymm _ (width_le _ _ _)
    obtain ⟨a,ha⟩ := width_at (Y (V := V) z) U
    rw [← ha,eval,eval,hx]
    rcases (S.level_nonneg j a).eq_or_lt with ho|ho
    · rw [← ho]
      exact add_le_add_left (hmax a (by simp [F,ho])) _
    have hs : slope a ≤ c := hmin a (by simp [G,ho])
    have ha' := (div_le_iff₀ (by positivity : (0:ℝ)<2*(S.level j a:ℝ))).mp hs
    rw [Int.cast_zero]; linarith
  obtain ⟨b,hb⟩ := extreme hx hy hu (hu.trans he)
  exact ⟨c,b,hb.trans (hnode b)⟩

theorem exists_price [Fintype (S.First j)] [Nonempty (S.First j)] (u : R4 →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, width (Y (V := V) z) (u + c • S.normal j) = width (S.Z z j) u := by
  obtain ⟨c,a,ha⟩ := H.maximize u
  refine ⟨c,le_antisymm (ha.le.trans (width_le _ _ _)) ?_⟩
  obtain ⟨b,hb⟩ := width_at (S.Z z j) u
  rw [← hb]
  simpa [H.Z_zero] using S.Z_le b z (u + c • S.normal j)


end Ground
end Oda.Concrete.Smooth
