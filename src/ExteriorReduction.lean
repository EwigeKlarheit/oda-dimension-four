import Exterior
set_option autoImplicit false
namespace Oda.Exterior.Chart
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (F : Chart V)

theorem weight_lift (y : V) : F.weight (F.lift y) = y := by
  unfold weight lift
  abel

theorem lift_weight (z : V) : F.lift (F.weight z) = z := by
  unfold weight lift
  abel

theorem weight_mem {z : V} (hz : z ∈ F.M) (hh : F.t (z - (F.o + F.o)) = 1) :
    F.weight z ∈ F.L := by
  refine ⟨F.M.sub_mem (F.M.sub_mem hz (F.M.add_mem F.origin_mem F.origin_mem)) F.unit_mem, ?_⟩
  rw [weight, map_sub, hh, F.unit_height, sub_self]

theorem lift_mem {y : V} (hy : y ∈ F.L) :
    F.lift y ∈ F.M ∧ F.t (F.lift y - (F.o + F.o)) = 1 := by
  refine ⟨F.M.add_mem (F.M.add_mem hy.1 (F.M.add_mem F.origin_mem F.origin_mem)) F.unit_mem, ?_⟩
  rw [lift, map_sub, map_add, map_add, hy.2, F.unit_height]
  ring

theorem weight_of_pair {a b : V} (ha : a ∈ F.P) (hb : b ∈ F.P)
    (ha0 : F.t (a - F.o) = 0) (hb1 : F.t (b - F.o) = 1) :
    a - F.o ∈ F.C ∧ b - F.o - F.g ∈ F.E ∧
      (a - F.o) + (b - F.o - F.g) = F.weight (a + b) := by
  refine ⟨⟨by simpa using ha, ha0⟩, ⟨?_, ?_⟩, ?_⟩
  · rwa [show b - F.o - F.g + F.o + F.g = b by abel]
  · rw [map_sub, hb1, F.unit_height, sub_self]
  · unfold weight
    abel

/-- The real weight is in the Minkowski sum prior to the integrality question. -/
theorem real_weight {z : V} (hz : z ∈ F.double) (hh : F.t (z - (F.o + F.o)) = 1) :
    ∃ c ∈ F.C, ∃ e ∈ F.E, c + e = F.weight z := by
  obtain ⟨p, hp, rfl⟩ := hz
  have hhalf : F.t (p - F.o) = 1/2 := by
    simp only [map_sub, map_add] at hh ⊢
    linarith
  obtain ⟨a, ha, b, hb, ha0, hb1, he⟩ := F.half_section hp hhalf
  obtain ⟨hc, he', heq⟩ := F.weight_of_pair ha hb ha0 hb1
  exact ⟨_, hc, _, he', heq.trans (congrArg F.weight he)⟩

theorem lift_pair {c e : V} (hc : c ∈ F.C) (he : e ∈ F.E) :
    F.lift (c + e) ∈ F.double := by
  have hm := F.convexP hc.1 he.1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨_, hm, ?_⟩
  unfold lift
  module

/-- Both possible integral height allocations are included. -/
theorem allocations {a b : V} (ha : a ∈ F.P) (hb : b ∈ F.P)
    (ham : a ∈ F.M) (hbm : b ∈ F.M)
    (hh : F.t (a + b - (F.o + F.o)) = 1) :
    (F.t (a - F.o) = 0 ∧ F.t (b - F.o) = 1) ∨
    (F.t (a - F.o) = 1 ∧ F.t (b - F.o) = 0) := by
  rw [show a + b - (F.o + F.o) = (a - F.o) + (b - F.o) by abel, map_add] at hh
  obtain ⟨m, hm⟩ := F.integral _ (F.M.sub_mem ham F.origin_mem)
  obtain ⟨n, hn⟩ := F.integral _ (F.M.sub_mem hbm F.origin_mem)
  have h0 := F.lower _ ha
  have h1 := F.lower _ hb
  rw [hm] at h0
  rw [hn] at h1
  rw [hm, hn] at hh ⊢
  have h0' : 0 ≤ m := by exact_mod_cast h0
  have h1' : 0 ≤ n := by exact_mod_cast h1
  have htotal : m + n = 1 := by exact_mod_cast hh
  have he : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) := by omega
  exact_mod_cast he

/-- Pointwise equivalence of integral witnesses. -/
theorem split_iff {z : V} (hh : F.t (z - (F.o + F.o)) = 1) :
    F.split z ↔ ∃ c ∈ F.C, ∃ e ∈ F.E, c ∈ F.L ∧ e ∈ F.L ∧ c + e = F.weight z := by
  constructor
  · rintro ⟨a, ha, b, hb, ham, hbm, hab⟩
    have ordered : ∃ u ∈ F.P, ∃ v ∈ F.P, u ∈ F.M ∧ v ∈ F.M ∧
        F.t (u - F.o) = 0 ∧ F.t (v - F.o) = 1 ∧ u + v = z := by
      rcases F.allocations ha hb ham hbm (hab.symm ▸ hh) with ⟨ha0,hb1⟩ | ⟨ha1,hb0⟩
      · exact ⟨a, ha, b, hb, ham, hbm, ha0, hb1, hab⟩
      · exact ⟨b, hb, a, ha, hbm, ham, hb0, ha1, (add_comm b a).trans hab⟩
    obtain ⟨u, hu, v, hv, hum, hvm, hu0, hv1, he⟩ := ordered
    obtain ⟨hc, he', heq⟩ := F.weight_of_pair hu hv hu0 hv1
    exact ⟨_, hc, _, he', ⟨F.M.sub_mem hum F.origin_mem, hc.2⟩,
      ⟨F.M.sub_mem (F.M.sub_mem hvm F.origin_mem) F.unit_mem, he'.2⟩,
      heq.trans (congrArg F.weight he)⟩
  · rintro ⟨c, hc, e, he, hcl, hel, hce⟩
    refine ⟨_, hc.1, _, he.1, F.M.add_mem hcl.1 F.origin_mem,
      F.M.add_mem (F.M.add_mem hel.1 F.origin_mem) F.unit_mem, ?_⟩
    calc
      _ = F.lift (c + e) := by unfold lift; abel
      _ = z := by rw [hce, F.lift_weight]

/-- The §1 mixed equation is equivalent to decomposition of the actual
height-one layer of 2P. Neither side is here asserted for all smooth P. -/
theorem mixed_iff_heightOne : F.mixed ↔ F.heightOne := by
  constructor
  · intro hm z hz hmz hh
    have hmem : F.weight z ∈ {y | y ∈ F.L ∧ ∃ c ∈ F.C, ∃ e ∈ F.E, c + e = y} :=
      ⟨F.weight_mem hmz hh, F.real_weight hz hh⟩
    unfold mixed at hm
    rw [hm] at hmem
    exact (F.split_iff hh).mpr hmem
  · intro h
    apply Set.ext
    intro y
    constructor
    · rintro ⟨hy, c, hc, e, he, rfl⟩
      obtain ⟨hm, hh⟩ := F.lift_mem hy
      have hs := h _ (F.lift_pair hc he) hm hh
      have hw := (F.split_iff hh).mp hs
      rw [F.weight_lift] at hw
      exact hw
    · rintro ⟨c, hc, e, he, hcl, hel, rfl⟩
      exact ⟨⟨F.M.add_mem hcl.1 hel.1, by rw [map_add, hcl.2, hel.2, add_zero]⟩,
        c, hc, e, he, rfl⟩

end Oda.Exterior.Chart
