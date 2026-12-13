import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# ODA: the height-one exterior reduction

Source: frozen exterior manuscript (2026-12-12 17:42 UTC), §1, equation (1).
This file proves the reduction, *not* the surjectivity conjectured in Theorem 42.1.

The ambient space is a real vector space. M is an additive subgroup, t a linear
form integer-valued on M, and g is an integral transverse unit. P is the convex
hull of points of M and lies above its supporting plane through o ∈ M. No
assumption of normality, smoothness, discreteness or affine spanning is needed
for the equivalence below. In particular no interpolation lemma is assumed.
-/

set_option autoImplicit false

namespace Oda.Exterior

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Chart (V : Type*) [AddCommGroup V] [Module ℝ V] where
  P : Set V
  M : AddSubgroup V
  t : V →ₗ[ℝ] ℝ
  o : V
  g : V
  origin : o ∈ P
  origin_mem : o ∈ M
  unit_mem : g ∈ M
  unit_height : t g = 1
  integral : ∀ x ∈ M, ∃ n : ℤ, t x = (n : ℝ)
  lower : ∀ x ∈ P, 0 ≤ t (x - o)
  generated : ∃ S : Set V, (∀ x ∈ S, x ∈ M) ∧ P = convexHull ℝ S

namespace Chart

variable (F : Chart V)

/-- The horizontal lattice. -/
def L : Set V := {x | x ∈ F.M ∧ F.t x = 0}

/-- The translated facet and first slice as in the manuscript. -/
def C : Set V := {c | c + F.o ∈ F.P ∧ F.t c = 0}
def E : Set V := {e | e + F.o + F.g ∈ F.P ∧ F.t e = 0}

/-- The homogeneous dilation 2P, not an assumed sum of two integral points. -/
def double : Set V := {z | ∃ p ∈ F.P, p + p = z}

/-- The untranslated integral decomposition claim for a single point. -/
def split (z : V) : Prop :=
  ∃ a ∈ F.P, ∃ b ∈ F.P, a ∈ F.M ∧ b ∈ F.M ∧ a + b = z

def weight (z : V) : V := z - (F.o + F.o) - F.g
def lift (y : V) : V := y + (F.o + F.o) + F.g

/-- Equation (1) as an equality of sets; both inclusions are checked. -/
def mixed : Prop :=
  {y | y ∈ F.L ∧ ∃ c ∈ F.C, ∃ e ∈ F.E, c + e = y} =
  {y | ∃ c ∈ F.C, ∃ e ∈ F.E, c ∈ F.L ∧ e ∈ F.L ∧ c + e = y}

def heightOne : Prop :=
  ∀ z ∈ F.double, z ∈ F.M → F.t (z - (F.o + F.o)) = 1 → F.split z

theorem convexP : Convex ℝ F.P := by
  obtain ⟨S, _, h⟩ := F.generated
  rw [h]
  exact convex_convexHull _ _

/-- Integer levels: a lattice site lies on the bottom or at height at least one. -/
theorem gap {x : V} (hx : x ∈ F.P) (hm : x ∈ F.M) :
    F.t x = F.t F.o ∨ F.t F.o + 1 ≤ F.t x := by
  obtain ⟨n, hn⟩ := F.integral _ (F.M.sub_mem hm F.origin_mem)
  have h0 := F.lower x hx
  rw [hn] at h0
  have hn0 : 0 ≤ n := by exact_mod_cast h0
  rw [map_sub] at hn
  rcases (show n = 0 ∨ 1 ≤ n by omega) with h | h
  · left
    subst n
    simp only [Int.cast_zero] at hn
    linarith
  · right
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

/-- Separate the generating lattice sites into two convex regions and join them.
At height 1/2 the coefficient of the upper endpoint cannot exceed 1/2. Doubling
it stays in P, giving an actual point of the first slice. -/
theorem half_section {p : V} (hp : p ∈ F.P) (hh : F.t (p - F.o) = 1/2) :
    ∃ a ∈ F.P, ∃ b ∈ F.P, F.t (a - F.o) = 0 ∧ F.t (b - F.o) = 1 ∧
      a + b = p + p := by
  let A := F.P ∩ {x | F.t x = F.t F.o}
  let B := F.P ∩ {x | F.t F.o + 1 ≤ F.t x}
  have ca : Convex ℝ A := F.convexP.inter (convex_hyperplane F.t.isLinear _)
  have cb : Convex ℝ B := F.convexP.inter (convex_halfSpace_ge F.t.isLinear _)
  have ha : A.Nonempty := ⟨F.o, F.origin, rfl⟩
  obtain ⟨S, hint, hgen⟩ := F.generated
  have hs : S ⊆ F.P := hgen.symm ▸ subset_convexHull ℝ S
  have hsub : S ⊆ A ∪ B := by
    intro x hx
    rcases F.gap (hs hx) (hint x hx) with e | e
    · exact Or.inl ⟨hs hx, e⟩
    · exact Or.inr ⟨hs hx, e⟩
  have hp' : p ∈ convexHull ℝ S := hgen ▸ hp
  rw [map_sub] at hh
  have hb : B.Nonempty := by
    by_contra hempty
    have hsa : S ⊆ A := by
      intro x hx
      rcases hsub hx with e | e
      · exact e
      · exact False.elim (hempty ⟨x, e⟩)
    have hbot : F.t p = F.t F.o := (convexHull_min hsa ca hp').2
    linarith
  have hj : p ∈ convexJoin ℝ A B := by
    rw [← ca.convexHull_union cb ha hb]
    exact convexHull_mono hsub hp'
  obtain ⟨a, ⟨haP, hat⟩, u, ⟨huP, hut⟩, r, s, _, hs0, hrs, heq⟩ := mem_convexJoin.mp hj
  change F.t a = F.t F.o at hat
  change F.t F.o + 1 ≤ F.t u at hut
  have hty := congrArg F.t heq
  simp only [map_add, map_smul, smul_eq_mul, hat] at hty
  have hs2 : 0 ≤ 1 - 2 * s := by
    nlinarith [mul_le_mul_of_nonneg_left hut hs0, congrArg (fun x : ℝ => x * F.t F.o) hrs]
  let b := (1 - 2 * s) • a + (2 * s) • u
  have hbP : b ∈ F.P := F.convexP haP huP hs2 (by linarith : 0 ≤ 2 * s) (by ring)
  have he : a + b = p + p := by
    dsimp [b]
    rw [← heq, show r = 1 - s by linarith]
    module
  have hsum := congrArg F.t he
  simp only [map_add] at hsum
  refine ⟨a, haP, b, hbP, ?_, ?_, he⟩ <;> rw [map_sub] <;> linarith

end Chart
end Oda.Exterior
