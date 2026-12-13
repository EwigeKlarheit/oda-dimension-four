import Flat

/-! Slope changes come from actual simultaneous tight rows. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

variable (S) in
theorem on_ridge [Fintype I] {y : R4} (hy : ∀ i, S.normal i y ≤ (S.D z i:ℝ))
    {i j : I} (hi : S.normal i y = (S.D z i:ℝ)) (hj : S.normal j y = (S.D z j:ℝ)) :
    ∃ v : V, S.row i v = S.height i ∧ S.row j v = S.height j := by
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  let p := S.normal i + S.normal j
  obtain ⟨v,hv⟩ := width_at (Y (V:=V) z) p
  have hm : y ∈ convexHull ℝ (Set.range (Y (V:=V) z)) := (S.chart z).covered _ hy
  have hc : p y ≤ width (Y (V:=V) z) p := by
    apply convexHull_min _ (convex_halfSpace_le p.isLinear _) hm
    rintro _ ⟨u,rfl⟩
    exact width_le _ _ _
  rw [←hv] at hc
  simp only [p,LinearMap.add_apply] at hc
  have hi' : S.normal i (Y z v) ≤ (S.D z i:ℝ) := (S.chart z).feasible _ _
  have hj' : S.normal j (Y z v) ≤ (S.D z j:ℝ) := (S.chart z).feasible _ _
  exact ⟨v,(S.act z v i).mp (by change S.normal i (Y z v) = _;linarith),
    (S.act z v j).mp (by change S.normal j (Y z v) = _;linarith)⟩

namespace Walls
variable {W U T : S.Walls z}

structure Diagonal (P : W.Pole U T) where
  w : L4
  ga : W.p (w+w-z) = 1
  gb : U.p (w+w-z) = 1
  gc : T.p (w+w-z) = 1

namespace Pole
variable (P : W.Pole U T)

theorem diagonal [Fintype I] : Nonempty (Diagonal P) := by
  obtain ⟨w,h₁,h₂,h₃,_⟩ := W.lift4 U T P.full (S.height W.a-1) (S.height U.a-1)
    (S.height T.a-1) 0
  have hh (A : S.Walls z) (h : A.p w = S.height A.a-1) : A.p (w+w-z) = 1 := by
    have he := A.da
    unfold D at he
    rw [map_sub,map_add,h,p];omega
  exact ⟨w,hh W h₁,hh U h₂,hh T h₃⟩

theorem minus [Fintype I] : ∃ j, S.row j P.k = -1 := by
  have hn : -embed P.k ≠ 0 := by
    have hh : S.normal P.r (embed P.k) = 1 := by rw [normal,extend_at,P.val, Int.cast_one]
    rw [neg_ne_zero]; intro h;rw [h,map_zero] at hh;exact zero_ne_one hh
  obtain ⟨j,hj⟩ := S.goes hn
  rw [map_neg,normal,extend_at] at hj
  have h : 0 < -S.row j P.k := by exact_mod_cast hj
  have := P.units j
  exact ⟨j,by omega⟩

end Pole

namespace Diagonal
variable {P : W.Pole U T} (A : Diagonal P)

def d := A.w+A.w-z
def a (i : I) := S.row i A.d

theorem vertical [Fintype I] {r : I} (hk : S.row r P.k = 0) :
    -3 ≤ A.a r ∧ A.a r ≤ 3 := by
  let R : S.Ridge := ⟨S.base r,r,r,S.at_base r,S.at_base r⟩
  have h : Horizontal R P.k (S.row r) := by
    refine ⟨⟨-S.step (S.base r) r,?_⟩,hk,fun _ h _ => h,?_⟩
    · rw [map_neg,step,if_pos (S.at_base r),S.dual _ _ (S.at_base r),neg_neg]
    intro v hv
    exact ⟨0,by rw [zero_smul,add_zero];exact ⟨hv,hv⟩⟩
  exact h.bound (P:=P) A.ga A.gb A.gc

theorem corner [Fintype I] {i j : I} (h : S.row i P.k = 1 ∨ S.row i P.k = -1)
    {v : V} (hi : S.row i v = S.height i) (hj : S.row j v = S.height j) :
    -3 ≤ S.row i P.k*A.a j-S.row j P.k*A.a i ∧
      S.row i P.k*A.a j-S.row j P.k*A.a i ≤ 3 := by
  by_cases he : j=i
  · subst j;simp
  let R : S.Ridge := ⟨v,i,j,hi,hj⟩
  let q := S.row i P.k • S.row j - S.row j P.k • S.row i
  have hh : Horizontal R P.k q := by
    refine ⟨?_,?_,?_,?_⟩
    · have h₁ : S.row j (S.step v j) = -1 := by rw [step,if_pos hj,S.dual v j hj]
      have h₂ : S.row i (S.step v j) = 0 := by rw [step,if_pos hj,S.off _ _ _ hi hj (Ne.symm he)]
      refine ⟨(-S.row i P.k) • S.step v j,?_⟩
      rw [map_zsmul]
      simp only [q,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,
        Int.cast_id,h₁,h₂]
      rcases h with h|h <;> rw [h] <;> norm_num
    · simp only [q,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
      ring
    · intro x hx hy
      change S.row i x = 0 at hx
      change S.row j x = 0 at hy
      simp [q,hx,hy]
    intro x hx
    simp only [q,map_sub,map_zsmul,LinearMap.sub_apply,LinearMap.smul_apply,
      ←Int.cast_smul_eq_zsmul ℝ,smul_eq_mul] at hx
    refine ⟨-(S.row i P.k:ℝ)*S.normal i x,?_⟩
    change S.normal i _ = 0 ∧ S.normal j _ = 0
    simp only [map_add,map_smul,smul_eq_mul,normal,extend_at]
    rcases h with h|h <;> rw [h] at hx ⊢ <;> push_cast at hx ⊢ <;> constructor <;> linarith
  have hb := hh.bound (P:=P) A.ga A.gb A.gc
  simpa only [a,d,q,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    using hb

end Diagonal
end Walls
end Oda.Concrete.Smooth
