import Triple

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

structure Row where
  n : L4 →+ ℤ
  c : ℤ

namespace Row

def s (X : Row) (x : L4) := X.c + X.n x
def r (X : Row) (p : R4) := (X.c:ℝ) + extend X.n p

theorem at_int (X : Row) (x : L4) : X.r (embed x) = X.s x := by
  simp [r,s,extend_at]

theorem along (X : Row) (p v : R4) (t : ℝ) :
    X.r (p + t • v) = X.r p + t * extend X.n v := by
  simp [r,add_assoc]

theorem add (X : Row) (p v : L4) :
    X.s (p + v) = X.s p + X.n v := by simp [s,add_assoc]

theorem interpolate (X : Row) (p q : R4) (t : ℝ) :
    X.r (p + t • (q-p)) = (1-t)*X.r p + t*X.r q := by
  simp [r]
  ring

theorem diff (X : Row) (x y : L4) : X.n (y-x) = X.s y - X.s x := by
  rw [map_sub];unfold s;ring

theorem diff_real (X : Row) (p q : R4) : extend X.n (q-p) = X.r q - X.r p := by
  rw [map_sub];unfold r;ring

end Row

structure Pad where
  axis : Submodule ℝ R4
  a : L4
  code : L4 → Bool × Bool
  half : ∀ x y : L4, embed x - embed a ∈ axis → embed y - embed a ∈ axis → code x = code y →
    ∃ w : L4, w+w = x+y
  line : ∀ (f : R4 →ₗ[ℝ] ℝ) (r u v : R4), r ∈ axis → u ∈ axis → v ∈ axis →
    f r ≠ 0 → u ≠ 0 → f u = 0 → f v = 0 → ∃ t : ℝ, v = t • u

namespace Pad
variable (P : Pad)
def on (p : R4) := p - embed P.a ∈ P.axis
def site (x : L4) := P.on (embed x)

theorem add_axis {p d : R4} (hp : P.on p) (hd : d ∈ P.axis) : P.on (p+d) := by
  unfold on;rw [add_sub_right_comm]
  exact P.axis.add_mem hp hd

theorem diff {p q : R4} (hp : P.on p) (hq : P.on q) : p-q ∈ P.axis := by
  simpa only [sub_sub_sub_cancel_right] using P.axis.sub_mem
    (show p - embed P.a ∈ P.axis from hp) (show q - embed P.a ∈ P.axis from hq)

theorem pair_half {x y : L4} (hx : P.site x) (hy : P.site y) (he : P.code x = P.code y) :
    ∃ w : L4, P.site w ∧ ∀ X : Row, 2 * X.s w = X.s x + X.s y := by
  obtain ⟨w,hw⟩ := P.half x y hx hy he
  have hw' : embed w = embed x + (1/2:ℝ) • (embed y - embed x) := by
    have e := congrArg embed hw
    rw [map_add,map_add] at e
    calc
      _ = (1/2:ℝ) • (embed w + embed w) := by rw [smul_add,← add_smul];norm_num
      _ = _ := by rw [e];module
  refine ⟨w,?_,?_⟩
  · unfold site;rw [hw']
    exact P.add_axis hx (P.axis.smul_mem _ (P.diff hy hx))
  intro X
  have h := congrArg X.n hw
  rw [map_add,map_add] at h
  unfold Row.s
  omega

end Pad

end Oda.Concrete.Planar

