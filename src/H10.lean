import H9

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (A : I → Row)

theorem step_back (hp : P.pinned A) {p : R4} (h : P.body A p) {i j : I}
    (hi : (A i).r p = 0) (hj : (A j).r p = 0) {e r : L4}
    (he : P.guard A i e) (hj' : (A j).n e < 0)
    (hr : embed r ∈ P.axis) (hr' : (A i).n r ≠ 0)
    (he₀ : embed e ∈ P.axis) (he₁ : (A i).n e = 0) (he₂ : e ≠ 0) :
    ∃ m : L4, embed m = p := by
  obtain ⟨k,hk,hk'⟩ := P.at_guard A hp h hi hj he hj'
  obtain ⟨x,hx,hx'⟩ := hp i
  have h₁ : extend (A i).n (p - embed x) = 0 := by
    rw [Row.diff_real,hi,Row.at_int,hx'];norm_num
  have h₂ : extend (A i).n (embed r) ≠ 0 := by rw [extend_at];exact_mod_cast hr'
  have h₃ : extend (A i).n (embed e) = 0 := by rw [extend_at,he₁];norm_num
  obtain ⟨t,ht⟩ := P.line _ _ _ _ hr he₀ (P.diff h.1 hx.1) h₂ (e_ne he₂) h₃ h₁
  have hn := congrArg (extend (A k).n) ht
  rw [Row.diff_real,Row.at_int,hk',map_smul,smul_eq_mul,extend_at,hk] at hn
  have ht' : t = (A k).s x := by push_cast at hn;linarith
  refine ⟨x + (A k).s x • e,?_⟩
  rw [map_add,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,← ht',← ht]
  abel

theorem bottom [Fintype I] (hb : P.bounded A) (hpin : P.pinned A) (hf : P.fan A)
    {p : R4} (h : P.body A p) (i : I) (hi : (A i).r p = 0) (X : Row) :
    ∃ m, P.holds A m ∧ (A i).s m = 0 ∧ X.r p ≤ (X.s m:ℝ) := by
  obtain ⟨r,e,hr,hr',he,he',he₀,hpos,hneg⟩ := hf i
  have move (f : L4) (hfe : embed f ∈ P.axis) (hzero : (A i).n f = 0)
      (hne : f ≠ 0) (hg : P.guard A i f) (hp : 0 ≤ X.n f) :
      ∃ m, P.holds A m ∧ (A i).s m = 0 ∧ X.r p ≤ (X.s m : ℝ) := by
    obtain ⟨s,j,hs,hp',hj,hj'⟩ := P.hit A hb hfe (e_ne hne) h
    have hi' : (A i).r (p + s • embed f) = 0 := by
      simp [Row.along,hi,extend_at,hzero]
    rw [extend_at] at hj
    obtain ⟨m,hm⟩ := P.step_back A hpin hp' hi' hj' hg (by exact_mod_cast hj) hr hr'
      hfe hzero hne
    refine ⟨m,⟨?_,?_⟩,?_,?_⟩
    · unfold site;rw [hm];exact hp'.1
    · intro l
      have h' := hp'.2 l
      rw [← hm,Row.at_int] at h';exact_mod_cast h'
    · rw [← hm,Row.at_int] at hi';exact_mod_cast hi'
    rw [← Row.at_int,hm,Row.along,extend_at]
    exact le_add_of_nonneg_right (mul_nonneg hs (by exact_mod_cast hp))
  rcases le_total 0 (X.n e) with h|h
  · exact move _ he he' he₀ hpos h
  exact move (-e) (by rw [map_neg];exact P.axis.neg_mem he)
    (by rw [map_neg,he',neg_zero]) (neg_ne_zero.mpr he₀) hneg (by rw [map_neg];exact neg_nonneg.mpr h)

end Pad

end Oda.Concrete.Planar

