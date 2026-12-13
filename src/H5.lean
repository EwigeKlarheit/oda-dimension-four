import H4

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable {J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

theorem edge {x y v : L4} (hx : P.holds A x) (hy : P.holds A y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : embed v = t • embed (y-x)) : P.holds A (x+v) := by
  rw [map_sub] at he
  constructor
  · unfold site
    rw [map_add,he]
    exact P.add_axis hx.1 (P.axis.smul_mem _ (P.diff hy.1 hx.1))
  intro i
  have h : (0:ℝ) ≤ (A i).r (embed (x+v)) := by
    rw [map_add,he,Row.interpolate,Row.at_int,Row.at_int]
    have hh : (0:ℝ) ≤ (A i).s x := by exact_mod_cast hx.2 i
    have hh' : (0:ℝ) ≤ (A i).s y := by exact_mod_cast hy.2 i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hh) (mul_nonneg ht hh')
  rw [Row.at_int] at h;exact_mod_cast h

def prime (e : L4) := e ≠ 0 ∧ ∀ (v : L4) (t : ℝ), 0 < t → t < 1 → embed v ≠ t • embed e

structure Step (X U W : Row) (x y : L4) : Prop where
  hx : P.holds A x
  hy : P.holds A y
  eqx : X.s x = 0
  eqy : X.s y = 0
  ux : U.s x < 0
  uy : U.s x < U.s y
  wx : W.s y < W.s x
  wy : W.s y < 0

theorem step_min {X U W : Row} (hn : ∀ x, P.holds A x → 0 ≤ U.s x → 0 ≤ W.s x → False)
    (h : ∃ x y, P.Step A X U W x y) : ∃ x y, P.Step A X U W x y ∧ prime (y-x) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨_,⟨x,y,hh,rfl⟩,hm⟩ := Int.exists_greatest_of_bdd
    (P:=fun t => ∃ x y, P.Step A X U W x y ∧ U.s x - U.s y = t)
    ⟨0,by rintro _ ⟨x,y,h,rfl⟩;have := h.ux;have := h.uy;omega⟩
    ⟨_,a,b,ha,rfl⟩
  have hu := hh.ux
  have hv := hh.uy
  refine ⟨x,y,hh,sub_ne_zero.mpr (fun he => lt_irrefl (U.s x) (he ▸ hv)),?_⟩
  intro v t ht ht' he
  have hxy := P.edge A hh.hx hh.hy ht.le ht'.le he
  have hi (Q : Row) : (Q.s (x+v):ℝ) = (1-t)*Q.s x+t*Q.s y := by
    rw [← Row.at_int,map_add,he,map_sub,Row.interpolate,Row.at_int,Row.at_int]
  have hx : X.s (x+v) = 0 := by
    have h := hi X
    rw [hh.eqx,hh.eqy] at h
    norm_num at h
    exact h
  have between (Q : Row) (h : Q.s x < Q.s y) : Q.s x < Q.s (x+v) ∧ Q.s (x+v) < Q.s y := by
    have h₁ : (Q.s x:ℝ) < Q.s y := by exact_mod_cast h
    have e := hi Q
    have : (Q.s x:ℝ) < Q.s (x+v) ∧ (Q.s (x+v):ℝ) < Q.s y := by
      constructor <;> nlinarith
    exact_mod_cast this
  have h₂ := between U hv
  have h₃ : W.s y < W.s (x+v) ∧ W.s (x+v) < W.s x := by
    have hi' : (W.s y:ℝ) < W.s x := by exact_mod_cast hh.wx
    have e := hi W
    have : (W.s y:ℝ) < W.s (x+v) ∧ (W.s (x+v):ℝ) < W.s x := by
      constructor <;> nlinarith
    exact_mod_cast this
  by_cases h₄ : U.s (x+v) < 0
  · have := hm _ ⟨x+v,y,⟨hxy,hh.hy,hx,hh.eqy,h₄,h₂.2,h₃.1,hh.wy⟩,rfl⟩
    omega
  have h₅ := lt_of_not_ge (hn _ hxy (le_of_not_gt h₄))
  have := hm _ ⟨x,x+v,⟨hh.hx,hxy,hh.eqx,hx,hu,h₂.1,h₃.2,h₅⟩,rfl⟩
  omega

end Pad

end Oda.Concrete.Planar

