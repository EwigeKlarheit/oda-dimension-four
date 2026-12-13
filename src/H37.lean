import H36

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (M : (A.pad h).Tip (bank S))

structure Walk (σ : ℤ) where
  base : Chosen M σ
  route : W.Track U M.x σ
  cost : ℤ
  lo : 0 ≤ cost
  hi : cost ≤ 2
  turn : route.m = base.route.m + cost • M.e
  start : route.i = base.route.i
  shape :
    (Kind M 0 1 route.j ∧ cost = 0) ∨
    (Kind M 1 1 route.j ∧ (bank S route.j).n base.route.m = -cost)
  endpt : route.atT (1/2) ∈ hull V

theorem go {σ : ℤ} (he : σ = 1 ∨ σ = -1) : Nonempty (Walk M σ) := by
  classical
  obtain ⟨C⟩ := balance M σ
  let Q := C.route
  by_cases hn : ∀ i, (bank S i).s M.x = 0 → 0 ≤ (bank S i).n Q.m
  · exact ⟨C,Q,0,le_rfl,by norm_num,by rw [zero_smul,add_zero],rfl,
      .inl ⟨C.right,rfl⟩,Q.reach he (root M) hn⟩
  push Not at hn
  obtain ⟨k,hk,hk'⟩ := hn
  let T := Finset.univ.filter (fun i => (bank S i).s M.x = 0)
  obtain ⟨l,hl,hl'⟩ := Finset.exists_min_image T (fun i => (bank S i).n Q.m)
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have hl₁ := (Finset.mem_filter.mp hl).2
  have hl₂ := (hl' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)).trans_lt hk'
  have hl₃ : Kind M 1 1 l := by
    rcases live_shape M l hl₁ with h|h|h
    · exact (hl₂.not_ge (C.minimum l (.inl ⟨hl₁,h⟩))).elim
    · exact (hl₂.not_ge (C.minimum l (.inr ⟨hl₁,h⟩))).elim
    exact ⟨hl₁,h⟩
  let c := -(bank S l).n Q.m
  have hc : 0 ≤ c := neg_nonneg.mpr hl₂.le
  have hc' : c ≤ 2 := by
    have := Q.rate he (t:=0) (by simpa [Track.atT] using root M)
      (k:=l) (by simp [Track.real_at,hl₁])
    unfold c;omega
  let y := Q.m + c • M.e
  have hr (i) : (bank S i).n y = (bank S i).n Q.m + c * (bank S i).n M.e := by
    unfold y;rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  have hv : W.p M.e = 0 ∧ U.p M.e = 0 := by simpa [on_vert,at_vec] using lateral M
  have h₀ := W.slot_of_steps U h (upright M) (lateral M) C.left.2.1 C.left.2.2 hl₃.2.2
  have hl₄ : (bank S l).n y = 0 := by rw [hr,hl₃.2.2,mul_one];exact add_neg_cancel _
  have hi : (bank S Q.i).n M.e = 0 := C.left.2.2
  let R : W.Track U M.x σ := ⟨Q.i,l,y,h₀,Q.hi,hl₁,
    by rw [map_add,map_zsmul,hv.1,smul_zero,add_zero,Q.wi],
    by rw [map_add,map_zsmul,hv.2,smul_zero,add_zero,Q.uj],
    by rw [hr,hi,mul_zero,add_zero,Q.i0],hl₄⟩
  refine ⟨⟨C,R,c,hc,hc',rfl,rfl,.inr ⟨hl₃,(neg_neg _).symm⟩,R.reach he (root M) ?_⟩⟩
  intro j hj
  change 0 ≤ (bank S j).n y
  rw [hr]
  have hmin := hl' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
  rcases live_shape M j hj with h|h|h
  · rw [h.2,mul_zero,add_zero];exact C.minimum j (.inl ⟨hj,h⟩)
  · rw [h.2,mul_one];unfold c;omega
  rw [h.2,mul_one];unfold c;omega

end Over

end Oda.Concrete.Smooth.Walls

