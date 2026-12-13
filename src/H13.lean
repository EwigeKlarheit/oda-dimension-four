import H12

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
namespace Mount
variable {P : Pad} {B : I → Row} {i : I} {e : L4} (M : P.Mount B i e)

theorem wedge (hf : P.wheel B) (j : I) (hj : 0 < (B j).n e) : (B j).n M.d ≤ 0 := by
  by_contra! h
  obtain ⟨f,⟨N⟩,_⟩ := hf j
  have allx (x : L4) (hx : P.holds B x) (h' : (B j).s x = 0) : embed x = embed M.x := by
    have hc := M.point j hx.1
    have h₀ := M.hx.2 j
    have h₁ := mul_nonneg (hx.2 i) h.le
    have h₂ := mul_nonneg (hx.2 M.k) hj.le
    refine M.fixed hx.1 ?_ ?_
    · have ht : (B i).s x ≤ (B i).s x * (B j).n M.d :=
        le_mul_of_one_le_right (hx.2 i) (by omega)
      have := hx.2 i;omega
    have ht : (B M.k).s x ≤ (B M.k).s x * (B j).n e :=
      le_mul_of_one_le_right (hx.2 M.k) (by omega)
    have := hx.2 M.k;omega
  have h₀ := allx _ N.hx N.tight
  have h₁ := allx _ N.hx' (by rw [Row.add,N.tight,N.ee,zero_add])
  rw [map_add,h₀] at h₁
  exact (e_ne N.nonzero) (add_left_cancel (h₁.trans (add_zero _).symm))

include M in
theorem protect (hf : P.wheel B) (A : I → Row) (ha : ∀ i, (A i).n = -(B i).n) :
    P.guard A i e := by
  intro j hj
  rw [ha,AddMonoidHom.neg_apply] at hj
  have h := M.wedge hf j (by omega)
  refine ⟨M.k,by rw [ha,AddMonoidHom.neg_apply,M.ek],?_⟩
  intro v hv hi hjv
  simp only [ha,map_neg,LinearMap.neg_apply,neg_nonneg] at hi hjv ⊢
  have h' : ((B j).n M.d:ℝ) ≤ 0 := by exact_mod_cast h
  have h'' : 0 < ((B j).n e:ℝ) := by exact_mod_cast (show 0 < (B j).n e by omega)
  by_contra! hk
  rw [M.eval j hv] at hjv
  exact (add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos hi h')
    (mul_pos hk h'')).not_ge hjv

include M in
theorem step_unique {f : L4} (hp : prime f) (hf : embed f ∈ P.axis) (hz : (B i).n f = 0) :
    embed f = embed e ∨ embed f = -embed e := by
  let t := (B M.k).n f
  have ht : embed f = (t : ℝ) • embed e := by
    have h := M.coords hf
    simpa only [extend_at,hz,Int.cast_zero,zero_smul,zero_add,t] using h
  have h₀ : t ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_smul] at ht
    exact e_ne hp.1 ht
  have h₁ (u : L4) (a : ℤ) (ha : 0 < a) (hu : embed f = (a:ℝ) • embed u) :
      embed f = embed u := by
    by_cases h : a = 1
    · simpa [h] using hu
    have h₂ : (1:ℝ)<a := by exact_mod_cast (show 1<a by omega)
    exfalso
    apply hp.2 u (1/a) (by positivity) ((div_lt_one (by positivity)).mpr h₂)
    rw [hu,smul_smul,one_div,inv_mul_cancel₀ (by positivity),one_smul]
  rcases lt_or_gt_of_ne h₀ with h|h
  · right
    rw [← map_neg]
    exact h₁ (-e) (-t) (neg_pos.mpr h) (by simpa using ht)
  exact .inl (h₁ e t h ht)

end Mount
end Pad

end Oda.Concrete.Planar

