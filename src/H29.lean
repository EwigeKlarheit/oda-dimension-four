import H28

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

variable [Fintype I]
theorem deck_regular (h : W.pair U) (a : L4) :
    (W.deck U h a).regular (bank S) := by
  intro p hp i j hi hj d hd hd' e he he' he'' x y
  obtain ⟨v,hv⟩ := common S ((bank_hull S).mp hp.2)
  rw [deck_axis] at hd he
  simp only [bank_form,LinearMap.neg_apply,neg_eq_zero] at hd' he' he''
  let R : S.Ridge := ⟨v,i,j,hv i hi,hv j hj⟩
  have hm : W.frame U R := W.wide U h hd he (neg_ne_zero.mp hd') he' (neg_ne_zero.mp he'')
  obtain ⟨m,hm,hm',hi',hj'⟩ := W.grid U hm 0 0 (-x) (-y)
  refine ⟨m,by simp [deck_axis,on_vert,at_vec,hm,hm'],?_⟩
  change S.row i m = -x at hi'
  change S.row j m = -y at hj'
  simp [bank,hi',hj']

theorem deck_bounded (h : W.pair U) (a : L4) : (W.deck U h a).bounded (bank S) := by
  intro d _ hd
  obtain ⟨i,hi⟩ := S.goes hd
  exact ⟨i,by rw [bank_form,LinearMap.neg_apply];exact neg_lt_zero.mpr hi⟩

theorem low (h : W.pair U) (hd : ∀ i, 3 ≤ S.D z i) :
    ∃ x : L4, W.p x = S.height W.a-1 ∧ U.p x = S.height U.a-1 ∧
      ∀ i, 0 < (bank S i).s x := by
  obtain ⟨d,hd₁,hd₂⟩ := h 1 0
  obtain ⟨t,ht,hp⟩ := nearby (S.inside_three hd) d
  let F := W.f + U.f
  let c : ℝ := S.height W.a + (S.height U.a:ℝ) - 3
  have he : c < F ((1/2:ℝ) • embed z+t • d) := by
    have h₁ : (2:ℝ)*S.height W.a-W.p z = 3 := by exact_mod_cast W.da
    have h₂ : (2:ℝ)*S.height U.a-U.p z = 3 := by exact_mod_cast U.da
    simp only [c,F,LinearMap.add_apply,map_add,map_smul,smul_eq_mul,at_vec,hd₁,hd₂]
    linarith
  by_contra! h'
  have hh : S.core ⊆ {q | F q ≤ c} := by
    refine convexHull_min ?_ (convex_halfSpace_le F.isLinear _)
    rintro _ ⟨x,hx,rfl⟩
    have hh (i) : S.row i x ≤ S.height i-1 := by
      have h' : S.normal i (embed x) ≤ (S.height i:ℝ)-1 := hx i
      rw [normal,extend_at] at h'
      exact_mod_cast h'
    have ha : W.p x ≤ S.height W.a - 1 := hh _
    have hb : U.p x ≤ S.height U.a - 1 := hh _
    have hn : W.p x + U.p x ≤ S.height W.a + S.height U.a - 3 := by
      by_contra! hn
      obtain ⟨i,hi⟩ := h' x (by omega) (by omega)
      rw [bank_int] at hi;have := hh i;omega
    change F (embed x) ≤ c
    rw [show F = W.f + U.f from rfl,LinearMap.add_apply,at_vec,at_vec]
    unfold c;exact_mod_cast hn
  exact he.not_ge (hh hp)

end Oda.Concrete.Smooth.Walls

