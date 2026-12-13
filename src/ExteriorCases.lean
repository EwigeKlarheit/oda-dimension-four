import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Arithmetic and finite comparisons for §41 in the frozen 17:42 UTC text.
The geometric inputs (lower-dimensional tests and construction of the
obstructions from §§38–39) are explicit hypotheses, not formalized here.
The two axes are independent; the witnesses for different extensions need
not be the same sites.
-/
set_option autoImplicit false
namespace Oda.Exterior.CaseII

variable {m α β e f g h p q : ℝ} {X Y Z W : Prop}

def Extension (m e f p q : ℝ) : Prop :=
  ∃ i j u : ℝ, 1 ≤ i ∧ 0 ≤ j ∧ e*i + f*j < 1+u ∧ u < q*(1+j) - (m+p)*i

/-- One row of the comparison preceding (156). -/
theorem cutoff (hm : 1 ≤ m) (he : 0 < e) (hp : 0 < p)
    (ht : Extension m e f p q) (hs : q ≤ f) : p + e < q := by
  obtain ⟨i, j, u, hi, hj, h1, h2⟩ := ht
  have h3 := mul_le_mul_of_nonneg_right hs hj
  have h4 := mul_le_mul_of_nonneg_left hi (show 0 ≤ m + p + e by linarith)
  linarith

/-- Equation (156); no coincidence of the two extending sites is assumed. -/
theorem doubleExtension (hm : 1 ≤ m) (he : 0 < e) (hp : 0 < p)
    (ha : Extension m e f p q) (hb : Extension m p q e f) :
    p + e < f ∧ p + e < q := by
  rcases le_total q f with hq | hf
  · have c := cutoff hm he hp ha hq
    exact ⟨c.trans_le hq, c⟩
  · have c := cutoff hm hp he hb hf
    exact ⟨by linarith, by linarith⟩

/-- What the upper tests in §41.1 require of the old 00 site provided by §39.
Here (Z,S)=(-i,-j); the strict lower U>1 is written Y + m*i > 1. -/
def FarSite (m α β g h : ℝ) : Prop :=
  ∃ i j : ℕ, ∃ y : ℝ, 1 < y + m*i ∧
    y < 1 - α*i - β*j ∧ y < 1 - (m+g)*i + h*(1+j)

/-- Derive (157), using the integer gap i ≥ j+1, not a strict real inequality alone. -/
theorem confinement (hs : m < α + β) (hb : 0 < β) (hg : 0 < g)
    (ht : FarSite m α β g h) : α < m ∧ g < h := by
  obtain ⟨i,j,y,hy,h00,h01⟩ := ht
  have hi : (0:ℝ) ≤ i := by exact_mod_cast Nat.zero_le i
  have hj : (0:ℝ) ≤ j := by exact_mod_cast Nat.zero_le j
  have ha : α < m := by
    by_contra! hbad
    linarith [mul_le_mul_of_nonneg_right hbad hi, mul_nonneg hb.le hj]
  have hij : j < i := by
    by_contra! hji
    have hji' : (i:ℝ) ≤ j := by exact_mod_cast hji
    linarith [mul_le_mul_of_nonneg_left hji' hb.le, mul_le_mul_of_nonneg_right hs.le hi]
  have hgap : (j:ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hij)
  refine ⟨ha, ?_⟩
  by_contra! hbad
  linarith [mul_le_mul_of_nonneg_left hgap hg.le,
    mul_le_mul_of_nonneg_right hbad (show (0:ℝ) ≤ 1+j by linarith)]

def JointMax (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ v ∈ T, ∀ w ∈ T, w.1 ≤ v.1 ∧ w.2 ≤ v.2

/-- A failure of simultaneous maximization on a finite nonempty set forces
an actual inversion. The tie-break by largest u at maximal j matters. -/
theorem inversion {T : Finset (ℕ × ℕ)} (hne : T.Nonempty) (h : ¬ JointMax T) :
    ∃ v ∈ T, ∃ w ∈ T, v.1 < w.1 ∧ w.2 < v.2 := by
  obtain ⟨a, ha, hj⟩ := T.exists_max_image Prod.fst hne
  let S := T.filter (fun v => v.1 = a.1)
  have has : a ∈ S := Finset.mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨w, hws, hu⟩ := S.exists_max_image Prod.snd ⟨a, has⟩
  obtain ⟨hw, hwj⟩ := Finset.mem_filter.mp hws
  by_contra hi
  apply h
  refine ⟨w, hw, ?_⟩
  intro v hv
  have hvj : v.1 ≤ a.1 := hj v hv
  refine ⟨hvj.trans_eq hwj.symm, ?_⟩
  rcases hvj.eq_or_lt with heq | hlt
  · exact hu v (Finset.mem_filter.mpr ⟨hv,heq⟩)
  · by_contra! hbad
    exact hi ⟨v,hv,w,hw,hlt.trans_eq hwj.symm,hbad⟩

/-- Constraints on the finite W sites in §41.2, with the geometric
consequence from §38.2 stated explicitly as absence of a joint maximum. -/
def Obstruction (f q : ℝ) (other : Prop) : Prop :=
  ∃ T : Finset (ℕ × ℕ), T.Nonempty ∧ ¬ JointMax T ∧
    ∀ v ∈ T, q*v.1 < 1+(v.2:ℝ) ∧ (v.2:ℝ) < f*(1+v.1) ∧ (0 < v.1 → other)

theorem obstruction_test (hf : 0 < f) (ht : Obstruction f q W) : q < f ∧ W := by
  obtain ⟨T, hne, hno, hall⟩ := ht
  obtain ⟨v,hv,w,hw,hj,hu⟩ := inversion hne hno
  obtain ⟨_,hvf,_⟩ := hall v hv
  obtain ⟨hwq,_,hother⟩ := hall w hw
  refine ⟨?_, hother (lt_of_le_of_lt (Nat.zero_le _) hj)⟩
  by_contra! hbad
  have hj' : (v.1:ℝ) + 1 ≤ w.1 := by exact_mod_cast Nat.succ_le_of_lt hj
  have hu' : (w.2:ℝ) + 1 ≤ v.2 := by exact_mod_cast Nat.succ_le_of_lt hu
  have hw' : 0 ≤ (w.1:ℝ) := by exact_mod_cast Nat.zero_le w.1
  linarith [mul_le_mul_of_nonneg_left hj' hf.le, mul_le_mul_of_nonneg_right hbad hw']

/-- Geometric inputs per axis. On the Z axis X=extension of 10,
Y=extension of 11, W=extension of 11 along S. Swap the axes for S. -/
structure Axis (m α β e f g h p q : ℝ) (X Y W : Prop) : Prop where
  first : X → Extension m e f p q
  second : Y → Extension m p q e f
  far : ¬X → FarSite m α β g h
  obstruction : X → ¬Y → Obstruction f q W

/-- §41.2 under the geometric inputs for both axes. -/
theorem not_alone (hm : 1 ≤ m) (hs : m < α + β)
    (ha : 0 < α) (he : 0 < e) (hf : 0 < f) (hh : 0 < h)
    (hp : 0 < p) (hq : 0 < q)
    (a : Axis m α β e f g h p q X Y W) (b : Axis m β α h g f e q p Z W Y) :
    X → Y := by
  intro hx
  by_contra hy
  obtain ⟨hsmall,hw⟩ := obstruction_test hf (a.obstruction hx hy)
  have hx' := cutoff hm he hp (a.first hx) hsmall.le
  by_cases hz : Z
  · have hz' := doubleExtension hm hh hq (b.first hz) (b.second hw)
    linarith [hz'.2]
  · have hc := confinement (by linarith : m < β + α) ha hf (b.far hz)
    linarith [hc.2]

/-- §41.3, first sentence through confinement of 10. -/
theorem no_extension (hm : 1 ≤ m) (hs : m < α + β)
    (ha : 0 < α) (hb : 0 < β) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hh : 0 < h) (hp : 0 < p) (hq : 0 < q)
    (a : Axis m α β e f g h p q X Y W) (b : Axis m β α h g f e q p Z W Y) :
    ¬ X := by
  intro hx
  have hy := not_alone hm hs ha he hf hh hp hq a b hx
  have dx := doubleExtension hm he hp (a.first hx) (a.second hy)
  by_cases hz : Z
  · have hw := not_alone hm (by linarith : m < β + α) hb hh hg he hq hp b a hz
    have dz := doubleExtension hm hh hq (b.first hz) (b.second hw)
    linarith [dx.2, dz.2]
  · have hc := confinement (by linarith : m < β + α) ha hf (b.far hz)
    linarith [dx.1,hc.2]

/-- The final slope contradiction. The slope pair equality is entered
coordinate by coordinate as after (154); the upper test sums are derived. -/
theorem slope_exclusion (hm : 1 ≤ m) (hs : m < α + β)
    (ha : 0 < α) (hb : 0 < β) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hh : 0 < h) (hp : 0 < p) (hq : 0 < q)
    (a : Axis m α β e f g h p q X Y W) (b : Axis m β α h g f e q p Z W Y)
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hn : u + v + w = 1)
    (hx : m+p = u*α + v*(-e) + w*(m+g))
    (hy : m+q = u*β + v*(m+f) + w*(-h)) : False := by
  have hs' : m < β + α := by linarith
  have nx := no_extension hm hs ha hb he hf hg hh hp hq a b
  have nz := no_extension hm hs' hb ha hh hg hf he hq hp b a
  obtain ⟨ham,hgh⟩ := confinement hs hb hg (a.far nx)
  obtain ⟨hbm,hfe⟩ := confinement hs' ha hf (b.far nz)
  have t0 := mul_lt_mul_of_pos_left (show α + β < 2*m by linarith) hu
  have t1 := mul_lt_mul_of_pos_left (show -e + (m+f) < 2*m by linarith) hv
  have t2 := mul_lt_mul_of_pos_left (show (m+g) + -h < 2*m by linarith) hw
  have ht := congrArg (fun t : ℝ => t*(2*m)) hn
  dsimp at ht
  linarith only [hp, hq, hx, hy, ht, t0, t1, t2]

end Oda.Exterior.CaseII
