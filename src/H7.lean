import H6

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable {J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

def grows (X U W : Row) : Prop :=
    ∃ r e : L4, embed r ∈ P.axis ∧ embed e ∈ P.axis ∧
      0 < X.n r ∧ 0 < U.n e ∧ W.n e < 0 ∧
      ∀ d, embed d ∈ P.axis →
        (0 < X.n d ↔ 0 < U.n e * W.n d - W.n e * U.n d)

theorem from_long {U W : Row} (i : I) (hi : P.critical A B (A i)) (ha : P.Integral A)
    (hn : ∀ x, P.holds A x → 0 ≤ U.s x → 0 ≤ W.s x → False)
    (hb : ∀ q, P.body B q → 0 ≤ U.r q ∧ 0 ≤ W.r q) (ht : P.reach B (A i)) :
    P.grows (A i) U W := by
  obtain ⟨hs,v,hv,hv'⟩ := hi
  obtain ⟨x,y,hxy,hprim⟩ := P.straddle A B i hs ha hn hb
  let e := y-x
  let r := x-v
  have he : embed e ∈ P.axis := by rw [map_sub];exact P.diff hxy.hy.1 hxy.hx.1
  have hr : embed r ∈ P.axis := by rw [map_sub];exact P.diff hxy.hx.1 hv
  have hX : (A i).n e = 0 := by rw [Row.diff,hxy.eqy,hxy.eqx,sub_zero]
  have hR : 0 < (A i).n r := by rw [Row.diff,hxy.eqx];omega
  have hu : 0 < U.n e := by rw [Row.diff];exact sub_pos.mpr hxy.uy
  have hw : W.n e < 0 := by rw [Row.diff];exact sub_neg.mpr hxy.wx
  refine ⟨r,e,hr,he,hR,hu,hw,?_⟩
  let g := (U.n e : ℝ) • extend W.n - (W.n e : ℝ) • extend U.n
  have hu' : 0 < (U.n e : ℝ) := by exact_mod_cast hu
  have hw' : (W.n e : ℝ) < 0 := by exact_mod_cast hw
  have hge : g (embed e)=0 := by simp [g,extend_at,mul_comm]
  have hne : embed e ≠ 0 := by
    intro h
    have := extend_at U.n e
    rw [h,map_zero] at this;linarith
  have hf : extend (A i).n (embed r) ≠ 0 := by rw [extend_at];exact_mod_cast hR.ne'
  have hf' : extend (A i).n (embed e) = 0 := by rw [extend_at,hX];norm_num
  obtain ⟨q,hq,hq',haq⟩ := ht e hprim he hX
  have hq₀ : q-embed x ∈ P.axis := P.diff hq.1 hxy.hx.1
  have ht₁ : 0 ≤ extend (A i).n (q-embed x) := by
    rw [Row.diff_real,Row.at_int,hxy.eqx];simpa using haq
  have ht₂ : 0 < g (q-embed x) := by
    have hu₀ := (hb q hq).1
    have hw₀ := (hb _ hq').2
    have hvu : (U.s x : ℝ) < 0 := by exact_mod_cast hxy.ux
    have hvw : (W.s y : ℝ) < 0 := by exact_mod_cast hxy.wy
    have heq : W.r (q+embed e) = W.r q + (W.n e:ℝ) := by simp [Row.r,extend_at,add_assoc]
    have hxy' : (W.n e:ℝ) = (W.s y:ℝ) - W.s x := by rw [Row.diff];push_cast;rfl
    have hqU : 0 < extend U.n (q-embed x) := by rw [Row.diff_real,Row.at_int];linarith
    have hqW : 0 < extend W.n (q-embed x) := by rw [Row.diff_real,Row.at_int];linarith
    simp only [g,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hw' hqU).trans (mul_pos hu' hqW))
  intro d hd
  have h := P.directed hr he hd hf hne hf' hge hq₀ ht₁ ht₂
  simp only [g,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,extend_at] at h
  exact_mod_cast h

end Pad

end Oda.Concrete.Planar

