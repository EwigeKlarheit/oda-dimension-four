import J21

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

def activeSet (S : Smooth V I) (v : V) := Finset.univ.filter (fun i => S.level i v = 0)

theorem active_eq (S : Smooth V I) (v : V) (i : I) :
    i ∈ S.activeSet v ↔ S.row i v = S.height i := by simp [activeSet,S.level_zero]

theorem active_card (S : Smooth V I) (v : V) : (S.activeSet v).card = 4 := by
  classical
  let A := S.activeSet v
  let e : R4 →ₗ[ℝ] (A → ℝ) := LinearMap.pi (fun j => S.normal j.val)
  have he : Function.Bijective e := by
    constructor
    · intro x y h
      apply sub_eq_zero.mp
      apply S.separates v
      intro i hi
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun h ⟨i,(S.active_eq _ _).mpr hi⟩)
    intro x
    refine ⟨∑ j : A, (-x j) • embed (S.step v j.val),?_⟩
    ext i
    have ha := (S.active_eq _ _).mp i.property
    change S.normal i.val _ = _
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul,S.at_step v _ ha,smul_eq_mul];ring
    · intro j _ hj
      rw [map_smul,S.off_step v _ _ ha (fun h => hj (Subtype.ext h.symm)),smul_zero]
    simp
  have hh := (LinearEquiv.ofBijective e he).finrank_eq
  simpa [R4,A] using hh.symm

omit [Fintype I] in
theorem sl_iff (S : Smooth V I) (d : L4) : Site V 1 d ↔ ∀ i, 0 ≤ S.sl i d := by
  rw [one_site,S.exact_hull]
  change (∀ i, extend (S.row i) (embed d) ≤ S.height i) ↔ _
  simp only [sl,sub_nonneg,extend_at,Int.cast_le]

end Oda.Concrete.Smooth

