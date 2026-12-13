import H19

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)
theorem length_bound {x y e : L4} (k l : I)
    (hk : 0 < (B k).s y) (hl : 0 < (B l).s x) (hl' : (B l).s y = 0)
    (heq : embed y-embed x = ((B k).s y:ℝ) • embed e) : (B k).s y ≤ (B l).s x := by
  have h := congrArg (extend (B l).n) heq
  rw [Row.diff_real,Row.at_int,Row.at_int,hl',map_smul,smul_eq_mul,extend_at] at h
  have h' : 0 - (B l).s x = (B k).s y * (B l).n e := by exact_mod_cast h
  have h'' : (B l).n e ≤ -1 := by
    by_contra! ha
    have := mul_nonneg hk.le (show 0 ≤ (B l).n e by omega)
    omega
  nlinarith

theorem mounted (hg : P.regular B) {x y r : R4} (hx : P.body B x)
    (hy : P.body B y) (i k l : I) (hi : (B i).r x = 0) (hi' : (B i).r y = 0)
    (hk : (B k).r x = 0) (hl : (B l).r y = 0)
    (hk' : 0 < (B k).r y) (hl' : 0 < (B l).r x)
    (hr : r ∈ P.axis) (hr' : extend (B i).n r ≠ 0) :
    ∃ e, Nonempty (P.Mount B i e) ∧ Nonempty (P.Mount B i (-e)) := by
  obtain ⟨u,rfl⟩ := P.cross B hg hx i k hi hk hr (P.diff hy.1 hx.1) hr'
    (by rw [Row.diff_real,hi',hi,sub_self]) (by rw [Row.diff_real,hk,sub_zero];exact hk'.ne')
  obtain ⟨v,rfl⟩ := P.cross B hg hy i l hi' hl hr (P.diff hx.1 hy.1) hr'
    (by rw [Row.diff_real,hi,hi',sub_self]) (by rw [Row.diff_real,hl,sub_zero];exact hl'.ne')
  simp only [Row.at_int,Int.cast_eq_zero,Int.cast_pos] at hi hi' hk hl hk' hl'
  have hu := P.int_of_real B hx
  have hv := P.int_of_real B hy
  obtain ⟨e,he,he'⟩ := P.endpoint B hg hu hv i k hi hi' hk hk' hr hr'
  obtain ⟨f,hf,hf'⟩ := P.endpoint B hg hv hu i l hi' hi hl hl' hr hr'
  have h := (length_bound B k l hk' hl' hl he').antisymm (length_bound B l k hl' hk' hk hf')
  have e' : f = -e := by
    rw [← h,← neg_sub,he',← smul_neg,← map_neg] at hf'
    have eq := smul_right_injective R4
      (show ((B k).s v:ℝ) ≠ 0 by exact_mod_cast hk'.ne') hf'
    exact Oda.Assembly.embed_inj eq.symm
  exact ⟨e,he,e' ▸ hf⟩
end Pad

end Oda.Concrete.Planar

