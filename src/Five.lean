import Hullcut

/-! The 5/4 inclusion, with the actual topological interior of the
convex hull of the interior lattice points, not just ambient slack. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

theorem nearby {x : R4} {U : Set R4} (hx : x ∈ interior U) (w : R4) :
    ∃ t : ℝ, 0 < t ∧ x+t • w ∈ U := by
  let f := fun t : ℝ => x+t • w
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hm : (0:ℝ) ∈ f ⁻¹' interior U := by simpa [f] using hx
  obtain ⟨a,b,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage hf).mem_nhds hm)
  obtain ⟨t,ht,ht'⟩ := exists_between h.2
  exact ⟨t,ht,interior_subset (h' ⟨h.1.trans ht,ht'⟩)⟩

theorem strict_open (t : ℝ) : IsOpen {x | ∀ i, S.normal i x < (S.height i:ℝ)-t} := by
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt (S.normal i).continuous_of_finiteDimensional continuous_const)

theorem strict_hull {x : R4} :
    x ∈ interior (hull V) ↔ ∀ i, S.normal i x < (S.height i:ℝ) := by
  constructor
  · intro h i
    let w := embed (S.step (S.base i) i)
    obtain ⟨t,ht,hx⟩ := nearby h (-w)
    have hm : S.normal i (x+t • (-w)) ≤ S.height i := (S.exact_hull _).mp hx i
    rw [map_add,map_smul,map_neg,show S.normal i w = -1 from S.at_step _ _ (S.at_base i),
      smul_eq_mul] at hm
    linarith
  intro h
  apply mem_interior.mpr
  refine ⟨_,?_,S.strict_open 0,fun i => by simpa using h i⟩
  intro z hz
  exact (S.exact_hull _).mpr (fun i => (show S.normal i z < _ by simpa using hz i).le)

theorem adj_lattice (v : L4) :
    S.adj (embed v) ↔ embed v ∈ interior (hull V) := by
  rw [S.strict_hull]
  unfold adj
  apply forall_congr'
  intro i
  rw [normal,extend_at]
  have h : S.row i v ≤ S.height i - 1 ↔ S.row i v < S.height i := by omega
  exact_mod_cast h

theorem core_eq : S.core = convexHull ℝ (embed '' {v : L4 | embed v ∈ interior (hull V)}) := by
  simp_rw [core,S.adj_lattice]

theorem five_fourths {y : R4} (h : ∀ i, S.normal i y ≤ (S.height i:ℝ)-5/4) : y ∈ S.core := by
  apply (S.cuts_complete y).mpr
  refine ⟨fun i => by linarith [h i],?_⟩
  intro x _ B _
  have hh (i) : 1/4 ≤ B.slack y i := by
    unfold Frame.slack
    linarith [h (B.b i)]
  have h' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul] at h'
  unfold Frame.cut
  norm_num at h'
  exact h'

theorem inside_three {z : L4} (hd : ∀ i, 3 ≤ S.D z i) :
    (1/2:ℝ) • embed z ∈ interior S.core := by
  apply mem_interior.mpr
  refine ⟨_,fun y hy => S.five_fourths (fun i => (hy i).le),S.strict_open (5/4),?_⟩
  intro i
  rw [map_smul,smul_eq_mul,normal,extend_at]
  have h : (3:ℝ) ≤ S.D z i := by exact_mod_cast hd i
  rw [D] at h
  push_cast at h
  linarith

end Oda.Concrete.Smooth
