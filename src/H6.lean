import H5

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable {J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

def reach (X : Row) := ∀ e : L4, prime e → embed e ∈ P.axis → X.n e = 0 →
    ∃ q, P.body B q ∧ P.body B (q+embed e) ∧ 0 ≤ X.r q

theorem straddle {U W : Row} (i : I) (h : P.meets A B (A i)) (ha : P.Integral A)
    (hn : ∀ x, P.holds A x → 0 ≤ U.s x → 0 ≤ W.s x → False)
    (hb : ∀ q, P.body B q → 0 ≤ U.r q ∧ 0 ≤ W.r q) :
    ∃ x y, P.Step A (A i) U W x y ∧ prime (y-x) := by
  obtain ⟨p,hp,hp',hi⟩ := h
  obtain ⟨x,hx,hx',hxw⟩ := ha.side p hp i hi W
  obtain ⟨y,hy,hy',hyu⟩ := ha.side p hp i hi U
  have hu : 0 ≤ U.s y := by exact_mod_cast (hb p hp').1.trans hyu
  have hw : 0 ≤ W.s x := by exact_mod_cast (hb p hp').2.trans hxw
  have hu' : U.s x < 0 := lt_of_not_ge fun h => hn _ hx h hw
  have hw' : W.s y < 0 := lt_of_not_ge (hn _ hy hu)
  exact P.step_min A hn ⟨x,y,hx,hy,hx',hy',hu',hu'.trans_le hu,hw'.trans_le hw,hw'⟩

/-- A second row annihilating a nonzero tangent has the same orientation as
the first if they agree in sign at a test direction. -/
theorem aligned {f g : R4 →ₗ[ℝ] ℝ} {r u v : R4} (hr : r ∈ P.axis) (hu : u ∈ P.axis)
    (hv : v ∈ P.axis) (hfr : f r ≠ 0) (hue : u ≠ 0)
    (hfu : f u = 0) (hgu : g u = 0) : g v * f r = f v * g r := by
  let t := f v / f r
  obtain ⟨s,hs⟩ := P.line f r u (v-t • r) hr hu (P.axis.sub_mem hv (P.axis.smul_mem _ hr))
    hfr hue hfu (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hfr,sub_self])
  have ht := congrArg g hs
  rw [map_sub,map_smul,map_smul,smul_eq_mul,hgu,smul_zero,sub_eq_zero] at ht
  rw [ht];unfold t
  field_simp

theorem directed {f g : R4 →ₗ[ℝ] ℝ} {r u v : R4} (hr : r ∈ P.axis) (hu : u ∈ P.axis)
    (hv : v ∈ P.axis) (hfr : f r ≠ 0) (hue : u ≠ 0)
    (hfu : f u = 0) (hgu : g u = 0) {w : R4} (hw : w ∈ P.axis)
    (hfw : 0 ≤ f w) (hgw : 0 < g w) :
    0 < f v ↔ 0 < g v := by
  have hj : f w ≠ 0 := by
    intro he
    have h := P.aligned hr hu hw hfr hue hfu hgu
    rw [he,zero_mul] at h
    exact (mul_ne_zero hgw.ne' hfr) h
  have ht := P.aligned hw hu hv hj hue hfu hgu
  rw [← mul_pos_iff_of_pos_right hgw,← ht,mul_pos_iff_of_pos_right (lt_of_le_of_ne hfw hj.symm)]

end Pad

end Oda.Concrete.Planar

