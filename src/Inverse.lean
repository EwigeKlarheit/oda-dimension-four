import Approx

/-! Invert a strictly positive moment map into a primal lattice metric
without changing either the lattice embedding or the integer rows. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

variable {X M : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup M]

structure DualMetric (X : Type*) [AddCommGroup X] [Module ℝ X] where
  j : (X →ₗ[ℝ] ℝ) →ₗ[ℝ] X
  symm : ∀ f g : X →ₗ[ℝ] ℝ, f (j g) = g (j f)
  positive : ∀ f : X →ₗ[ℝ] ℝ, f ≠ 0 → 0 < f (j f)

namespace DualMetric
variable (D : DualMetric X)

theorem nn (f : X →ₗ[ℝ] ℝ) : 0 ≤ f (D.j f) := by
  by_cases h : f = 0
  · simp [h]
  · exact (D.positive f h).le

theorem cs (f g : X →ₗ[ℝ] ℝ) : (f (D.j g))^2 ≤ f (D.j f) * g (D.j g) := by
  by_cases h : f = 0
  · simp [h]
  have hq := D.nn (f (D.j f) • g - f (D.j g) • f)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,D.symm g f] at hq
  apply le_of_mul_le_mul_left _ (D.positive f h)
  linarith

variable [FiniteDimensional ℝ X]

theorem bijective : Function.Bijective D.j := by
  letI : FiniteDimensional ℝ (X →ₗ[ℝ] ℝ) :=
    Subspace.instModuleDualFiniteDimensional (K:=ℝ) (V:=X)
  have hi : Function.Injective D.j := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro f hf
    change D.j f = 0 at hf
    change f = 0
    by_contra hn
    exact (D.positive f hn).ne' (by rw [hf,map_zero])
  refine ⟨hi,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj hi]
  exact Subspace.dual_finrank_eq

def inv : X ≃ₗ[ℝ] (X →ₗ[ℝ] ℝ) := (LinearEquiv.ofBijective D.j D.bijective).symm

theorem left (g : X →ₗ[ℝ] ℝ) : D.inv (D.j g) = g :=
  (LinearEquiv.ofBijective D.j D.bijective).symm_apply_apply g

theorem right (x : X) : D.j (D.inv x) = x :=
  (LinearEquiv.ofBijective D.j D.bijective).apply_symm_apply x

theorem inv_pos (x : X) (hx : x ≠ 0) : 0 < D.inv x x := by
  have h := D.positive (D.inv x) (D.inv.map_ne_zero_iff.mpr hx)
  rwa [D.right] at h

theorem inv_symm (x y : X) : D.inv x y = D.inv y x := by
  have h := D.symm (D.inv x) (D.inv y)
  rwa [D.right,D.right] at h

theorem inv_upper (f : X →ₗ[ℝ] ℝ) (x : X) :
    (f x)^2 ≤ f (D.j f) * D.inv x x := by
  have h := D.cs f (D.inv x)
  rwa [D.right] at h

theorem inv_lower (f : X →ₗ[ℝ] ℝ) {b U : ℝ}
    (hb : 0 < b) (hl : b ≤ f (D.j f))
    (hu : ∀ x, (f x)^2 ≤ U * D.inv x x) : b ≤ U := by
  have h := hu (D.j f)
  rw [D.left,sq] at h
  exact hl.trans (le_of_mul_le_mul_right h (hb.trans_le hl))

variable {G : Metric M} (A : Realization G X) (B : Coordinates M)

include B in
theorem point_finite (R : ℝ) :
    Set.Finite {x : M | D.inv (A.e x) (A.e x) ≤ R} := by
  let u := fun i => A.ext (B.row i)
  let c := fun m i => B.row i m
  have hi : Function.Injective c := by
    intro x y h
    rw [B.expansion x,B.expansion y]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun t : ℤ =>
      t • B.vec i) (congrFun h i))
  choose n hn using fun i => exists_int_gt (u i (D.j (u i))*R+1)
  let box := Set.univ.pi (fun i => Set.Icc (-n i) (n i))
  have hbox : box.Finite := Set.Finite.pi (fun i => Set.finite_Icc _ _)
  apply (hbox.preimage hi.injOn).subset
  intro x hx
  change D.inv (A.e x) (A.e x) ≤ R at hx
  apply Set.mem_univ_pi.mpr
  intro i
  have ht := (D.inv_upper (u i) (A.e x)).trans
    (mul_le_mul_of_nonneg_left hx (D.nn _))
  have he : u i (A.e x) = (c x i:ℝ) := A.row _ _
  rw [he] at ht
  have hs : -(n i:ℝ) ≤ c x i ∧ (c x i:ℝ) ≤ n i := by
    constructor <;> nlinarith [hn i, sq_nonneg ((c x i:ℝ) - 1/2),
      sq_nonneg ((c x i:ℝ) + 1/2)]
  change -n i ≤ c x i ∧ c x i ≤ n i
  exact_mod_cast hs

def metric : Metric M where
  g := {
    toFun := fun x => (D.inv (A.e x)).toAddMonoidHom.comp A.e
    map_zero' := by ext y; simp
    map_add' := by intro x y; ext t; simp
  }
  symm x y := D.inv_symm _ _
  nn x := by
    have h := D.nn (D.inv (A.e x))
    rw [D.right] at h
    exact h
  discrete := D.point_finite A B

def realize : Realization (D.metric A B) X where
  e := A.e
  form := D.inv.toLinearMap
  ext := A.ext
  agrees _ _ := rfl
  row := A.row
  spans := A.spans

theorem definite : (D.realize A B).Definite := D.inv_pos

end DualMetric
end Oda.Parity.Selling
