import J26

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

theorem reach (S : Smooth V I) (hd : ∀ j, 3 ≤ S.D z j) (i : I) : S.climb i (fun _ => False) := by
  by_contra h
  have hn : ∀ v : V, S.level i v ≤ 1 := by
    intro v;by_contra! h'
    exact h ⟨v,one_site.mpr (vertex v),show 2 ≤ S.level i v by omega,fun _ h => h.elim⟩
  have hh : -S.row i ≠ 0 := by
    obtain ⟨v,hv⟩ := S.touches i
    intro he
    have := S.dual v i hv; rw [neg_eq_zero.mp he,AddMonoidHom.zero_apply] at this;omega
  have he (v : V) : 2*(-S.row i) v - (-S.row i) z ≤ -1 := by
    have h₁ := hn v;have h₂ := hd i
    unfold level at h₁;unfold D at h₂;simp only [AddMonoidHom.neg_apply];omega
  obtain ⟨j,hj,_⟩ := S.shallow hd hh (fun v => (he v).trans (by omega))
  obtain ⟨v,hv⟩ := S.touches j
  have h₁ := he v;rw [←hj,hv] at h₁
  exact (show ¬3 ≤ S.D z j by unfold D;omega) (hd j)

theorem base_top (S : Smooth V I) (i : I) (p : L4 →+ ℤ) :
    ∃ v : V, S.level i v = 0 ∧ ∀ j, j ≠ i → 0 ≤ S.speed v p j := by
  classical
  let W := Finset.univ.filter (fun v : V => S.level i v = 0)
  obtain ⟨u,hu⟩ := S.touches i
  obtain ⟨v,hv,ht⟩ := W.exists_max_image (fun w => p w) ⟨u,by simp [W,S.level_zero,hu]⟩
  have h₁ := (Finset.mem_filter.mp hv).2
  refine ⟨v,h₁,?_⟩
  intro j hn
  by_contra! h
  have hj := S.live _ _ _ h.ne
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v j hj
  have hi := S.base_edge h₁ hj hn hw
  have hp : p w ≤ p v := ht w (by simp [W,hi])
  rw [hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at hp
  unfold speed at h
  have := mul_pos (by omega : 0 < k) (by omega : 0 < p (S.step v j))
  omega

end Oda.Concrete.Smooth

