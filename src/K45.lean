import K44

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

omit M [Fintype I] in
theorem bank_at (S : Smooth V I) (j : I) (x : L4) : (bank S j).r (embed x)=S.sl j x := by
  rw [Row.at_int,bank_int];rfl

theorem rail_top {p : R4} (hp : S.Faced i j t s p)
    (he : (S.plank i j t s).Nonempty) (f : R4 →ₗ[ℝ] ℝ) :
    ∃ x∈S.plank i j t s, f p ≤ f (embed x) := by
  obtain ⟨w,h,k,N,hh,hk⟩ := M.summit f
  obtain ⟨y,hy⟩ := he
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image (S.sites i j t s)
    (fun x => f (embed x)) ⟨y,sites_iff.mpr hy⟩
  have hx' := sites_iff.mp hx
  let A := -f (embed (S.step w h))
  let B := -f (embed (S.step w k))
  have hmin (u) (hu : u ∈ S.plank i j t s) :
      0≤A*((S.sl h u:ℝ)-S.sl h x)+B*((S.sl k u:ℝ)-S.sl k x) := by
    have hc := N.objective f (p:=embed u) (x:=x)
      (by rw [bank_at,hu.2.1,hx'.2.1])
      (by rw [bank_at,hu.2.2,hx'.2.2])
    rw [bank_at,bank_at] at hc
    unfold A B
    linarith only [hc,hm u (sites_iff.mpr hu)]
  have hv := N.rail_cost hp hx' hmin (neg_nonneg.mpr hh) (neg_nonneg.mpr hk)
  have hw := N.objective f (p:=p) (x:=x) (by rw [hp.1,hx'.2.1]) (by rw [hp.2.1,hx'.2.2])
  unfold A B at hv
  exact ⟨x,hx',by linarith only [hv,hw]⟩

theorem rail_hull {p : R4} (he : (S.plank i j t s).Nonempty) :
    S.Faced i j t s p ↔ p ∈ convexHull ℝ (embed '' S.plank i j t s) := by
  constructor
  · intro hp
    by_contra hn
    obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (((S.plank_fin i j t s).image embed).isCompact_convexHull ℝ).isClosed hn
    obtain ⟨x,hx,hf'⟩ := M.rail_top hp he f.toLinearMap
    exact ((hu _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)).trans hf).not_ge hf'
  intro hp
  have hh := S.face_hull i j t s hp
  refine ⟨hh.1,hh.2.1,fun U=>?_⟩
  let R := S.rail i j t s U
  have hv : convexHull ℝ (embed '' S.plank i j t s) ⊆
      {p | -(R.c:ℝ) ≤ extend R.n p} := by
    apply convexHull_min _ (convex_halfSpace_ge (extend R.n).isLinear _)
    rintro _ ⟨x,hx,rfl⟩
    have hb : 0≤R.r (embed x) := by rw [Row.at_int];exact_mod_cast rail_bound hx U
    unfold Row.r at hb;change -(R.c:ℝ) ≤ extend R.n (embed x);linarith
  have hc : -(R.c:ℝ) ≤ extend R.n p := hv hp
  change 0≤(R.c:ℝ) + extend R.n p;linarith

end Board

end Oda.Concrete.Smooth

