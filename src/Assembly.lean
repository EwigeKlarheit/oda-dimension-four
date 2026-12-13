import OdaXII
import ExteriorReduction

/-!
Connect the genuine translated slice of §1 to the *unchanged* XII theorem.
Here a family of supporting forms is an explicit parameter. No condition
that such forms detect all possible holes has been slipped into the type:
the complement is a separate, visible and nontrivial proof obligation.
-/
set_option autoImplicit false
open OdaXII
namespace Oda.Assembly

theorem add_embed (x y : L4) : embed4 (x + y) = embed4 x + embed4 y := by
  ext i
  simp [embed4]

theorem embed_inj : Function.Injective embed4 := by
  intro x y h
  funext i
  have e : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast e

def lattice : AddSubgroup R4 where
  carrier := Set.range embed4
  zero_mem' := ⟨0, by ext; simp [embed4]⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x+y, add_embed x y⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by ext; simp [embed4]⟩

/-- An integral supporting origin and a primitive transverse step.
For an application to §42 choose one such datum per actual facet. -/
structure Support (V : Finset L4) where
  o : L4
  g : L4
  t : R4 →ₗ[ℝ] ℝ
  origin : embed4 o ∈ hull V
  unit : t (embed4 g) = 1
  integral : ∀ x : L4, ∃ n : ℤ, t (embed4 x) = (n : ℝ)
  lower : ∀ x ∈ V, t (embed4 o) ≤ t (embed4 x)

variable {V : Finset L4}

def Support.chart (s : Support V) : Oda.Exterior.Chart R4 where
  P := hull V
  M := lattice
  t := s.t
  o := embed4 s.o
  g := embed4 s.g
  origin := s.origin
  origin_mem := ⟨s.o, rfl⟩
  unit_mem := ⟨s.g, rfl⟩
  unit_height := s.unit
  integral := by
    rintro _ ⟨x, rfl⟩
    exact s.integral x
  lower := by
    intro p hp
    rw [map_sub, sub_nonneg]
    have sub : embed4 '' (V : Set L4) ⊆ {x | s.t (embed4 s.o) ≤ s.t x} := by
      rintro _ ⟨x, hx, rfl⟩
      exact s.lower x hx
    exact convexHull_min sub (convex_halfSpace_ge s.t.isLinear _) hp
  generated := by
    refine ⟨embed4 '' (V : Set L4), ?_, rfl⟩
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

def Split (V : Finset L4) (z : L4) : Prop :=
  ∃ x y, Site V 1 x ∧ Site V 1 y ∧ x + y = z

theorem one_site {z : L4} : Site V 1 z ↔ embed4 z ∈ hull V := by
  simp [Site]

theorem two_site (s : Support V) (z : L4) :
    Site V 2 z ↔ embed4 z ∈ s.chart.double := by
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, by simpa [two_smul] using he⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨p, hp, by simpa [two_smul] using he⟩

theorem chart_split (s : Support V) (z : L4) :
    Split V z ↔ s.chart.split (embed4 z) := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨_, one_site.mp hx, _, one_site.mp hy, ⟨x,rfl⟩, ⟨y,rfl⟩, (add_embed x y).symm⟩
  · rintro ⟨_, hx, _, hy, ⟨x,rfl⟩, ⟨y,rfl⟩, he⟩
    exact ⟨x, y, one_site.mpr hx, one_site.mpr hy, embed_inj ((add_embed x y).trans he)⟩

def onFirst (s : Support V) (z : L4) : Prop :=
  s.t (embed4 z - (embed4 s.o + embed4 s.o)) = 1

theorem chart_mixed (s : Support V) :
    s.chart.mixed ↔ ∀ z, Site V 2 z → onFirst s z → Split V z := by
  rw [s.chart.mixed_iff_heightOne]
  constructor
  · intro h z hz hh
    exact (chart_split s z).mpr (h _ ((two_site s z).mp hz) ⟨z,rfl⟩ hh)
  · rintro h _ hz ⟨z,rfl⟩ hh
    exact (chart_split s z).mp (h z ((two_site s z).mpr hz) hh)

def remaining (faces : Set (Support V)) : Prop :=
  ∀ z, Site V 2 z → (¬ ∃ s ∈ faces, onFirst s z) → Split V z

theorem two_normal_iff (faces : Set (Support V)) :
    TwoNormal V ↔ ((∀ s ∈ faces, s.chart.mixed) ∧ remaining faces) := by
  constructor
  · intro h
    exact ⟨fun s _ => (chart_mixed s).mpr (fun z hz _ => h z hz), fun z hz _ => h z hz⟩
  · rintro ⟨hm, hr⟩ z hz
    by_cases he : ∃ s ∈ faces, onFirst s z
    · obtain ⟨s, hs, hsz⟩ := he
      exact (chart_mixed s).mp (hm s hs) z hz hsz
    · exact hr z hz he

theorem two_of_idp (h : IDP V) : TwoNormal V := by
  intro z hz
  obtain ⟨l, hl, hmem, hsum⟩ := h 2 (by decide) z hz
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  exact ⟨x, y, hmem x (by simp), hmem y (by simp), by simpa using hsum⟩

/-- Exact split of the original all-degrees IDP goal, for any specified
family of supports; the backward direction invokes the original XII proof. -/
theorem idp_iff (faces : Set (Support V)) :
    IDP V ↔ ((∀ s ∈ faces, s.chart.mixed) ∧ remaining faces) :=
  (Iff.intro two_of_idp (OdaXII.idp_of_twoNormal V)).trans (two_normal_iff faces)

end Oda.Assembly
