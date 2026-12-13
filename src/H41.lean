import H40

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

open scoped Pointwise

theorem finitely_many (V : Finset L4) : {x : L4 | embed x ∈ hull V}.Finite := by
  classical
  let n (i : Fin 4) := ∑ v ∈ V, |v i|
  apply (Set.Finite.pi (fun i : Fin 4 => Set.finite_Icc (-n i) (n i))).subset
  intro x hx
  apply Set.mem_univ_pi.mpr
  intro i
  let f : R4 →ₗ[ℝ] ℝ := LinearMap.proj i
  have h : hull V ⊆ {y | -(n i:ℝ) ≤ f y} ∩ {y | f y ≤ n i} := by
    refine convexHull_min ?_ ((convex_halfSpace_ge f.isLinear _).inter
      (convex_halfSpace_le f.isLinear _))
    rintro _ ⟨v,hv,rfl⟩
    have hn : |v i| ≤ n i :=
      Finset.single_le_sum (f:=fun v : L4 => |v i|) (fun _ _ => abs_nonneg _) hv
    change -(n i:ℝ) ≤ (v i:ℝ) ∧ (v i:ℝ) ≤ n i
    exact_mod_cast abs_le.mp hn
  have : -(n i:ℝ) ≤ (x i:ℝ) ∧ (x i:ℝ) ≤ n i := h hx
  change -n i ≤ x i ∧ x i ≤ n i
  exact_mod_cast this

theorem separate {E F : Set L4} (he : E.Finite) (hf : F.Finite)
    (h : ∀ f : R4 →ₗ[ℝ] ℝ, ∃ x ∈ E, ∃ y ∈ F, f (embed z) ≤ f (embed x) + f (embed y)) :
    embed z ∈ convexHull ℝ (embed '' E) + convexHull ℝ (embed '' F) := by
  by_contra hn
  obtain ⟨f,u,hu,hf'⟩ := geometric_hahn_banach_closed_point
    ((convex_convexHull _ _).add (convex_convexHull _ _))
    (((he.image embed).isCompact_convexHull ℝ).add ((hf.image embed).isCompact_convexHull ℝ)).isClosed hn
  obtain ⟨x,hx,y,hy,hxy⟩ := h f.toLinearMap
  have h' : f (embed x + embed y) < u := hu _
    (Set.add_mem_add (subset_convexHull ℝ _ ⟨x,hx,rfl⟩) (subset_convexHull ℝ _ ⟨y,hy,rfl⟩))
  rw [map_add] at h'
  exact (h'.trans hf').not_ge hxy

namespace Over
variable [Fintype I] (A h)

def crew := {x : L4 | (A.pad h).site x ∧ ∀ j, 0 < (bank S j).s x}

theorem finite_crew : (A.crew h).Finite := by
  apply (finitely_many V).subset
  intro x hx
  rw [Set.mem_setOf_eq,← bank_hull S]
  intro j;rw [Row.at_int];exact_mod_cast (hx.2 j).le

omit [Fintype I] in
theorem convex_body : Convex ℝ {p | W.fiber U m p} := by
  exact (convex_convexHull _ _).inter ((convex_hyperplane W.f.isLinear _).inter
    (convex_hyperplane U.f.isLinear _))

theorem bridge (A : W.Over U 2) (B : W.Over U 1) (hd : ∀ i, 3 ≤ S.D z i) :
    ∃ p, W.fiber U 1 p ∧ embed z-p ∈ convexHull ℝ (embed '' A.crew h) := by
  let F := {x | (B.pad h).holds (bank S) x}
  have hh (x) (hx : x ∈ F) : W.fiber U 1 (embed x) := by
    simpa using (B.body h).mp ((B.pad h).real_of_int _ hx)
  have hf : F.Finite := (finitely_many V).subset (fun x hx => (hh x hx).1)
  have hin : embed z ∈ convexHull ℝ (embed '' A.crew h) + convexHull ℝ (embed '' F) := by
    apply separate (A.finite_crew h) hf
    intro f
    obtain ⟨M,⟨C⟩,hi⟩ := summit A h f (σ:=1) (.inl rfl) rfl
    obtain ⟨N,⟨D⟩,_⟩ := summit B h f (σ:=-1) (.inr rfl) rfl
    exact ⟨_,hi,N.x,N.hx,C.enough hd D rfl⟩
  obtain ⟨x,hx,y,hy,he⟩ := hin
  have hc : Convex ℝ {p | W.fiber U 1 p} := by simpa using (convex_body (W:=W) (U:=U) (m:=1))
  refine ⟨y,convexHull_min ?_ hc hy,by rwa [← he,add_sub_cancel_right]⟩
  rintro _ ⟨p,hp,rfl⟩
  exact hh _ hp

end Over

end Oda.Concrete.Smooth.Walls

