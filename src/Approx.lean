import Lattice

/-! Integer odd approximants along an arbitrary dual line. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling
namespace Realization

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {G : Metric M} (A : Realization G X) (B : K4 ≃+ M)

def coord4 (i : Option (Fin 3)) : M →+ ℤ :=
  match i with
  | none => (AddMonoidHom.snd K3 ℤ).comp B.symm.toAddMonoidHom
  | some j => {
      toFun := fun m => (B.symm m).1 j
      map_zero' := by simp
      map_add' := by simp
    }

theorem coord_expansion (m : M) :
    m = ∑ i, coord4 B i m • generators B i := by
  rw [Fintype.sum_option,Fin.sum_univ_three]
  apply B.symm.injective
  simp only [generators,map_add,map_zsmul,B.symm_apply_apply]
  ext j
  · fin_cases j <;> simp [col4,unit3,top4,coord4]
  · simp [col4,top4,coord4]

end Realization

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
structure Coordinates (M : Type*) [AddCommGroup M] where
  I : Type
  finite : Fintype I
  vec : I → M
  row : I → M →+ ℤ
  expansion : ∀ m : M, m = ∑ i, row i m • vec i

attribute [instance] Coordinates.finite

namespace Coordinates

def four (B : K4 ≃+ M) : Coordinates M where
  I := Option (Fin 3)
  finite := inferInstance
  vec := Realization.generators B
  row := Realization.coord4 B
  expansion := Realization.coord_expansion B

def three {a b c : M} (H : Basis3 a b c) : Coordinates M where
  I := Fin 3
  finite := inferInstance
  vec := fun i => basis H (unit3 i)
  row := fun i => {
    toFun := fun m => ((basis H).symm m) i
    map_zero' := by simp
    map_add' := by simp
  }
  expansion m := by
    apply (basis H).symm.injective
    rw [map_sum,Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [map_zsmul,unit3]

theorem odd_row (B : Coordinates M) (z : M) (hz : ¬∃ m : M, z = (2:ℤ) • m) :
    ∃ p : M →+ ℤ, ∃ k : ℤ, p z = 2*k+1 := by
  by_contra! hn
  apply hz
  refine ⟨∑ i, (B.row i z/2) • B.vec i,?_⟩
  conv_lhs => rw [B.expansion z]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := hn (B.row i) (B.row i z/2)
  rw [smul_smul]
  exact congrArg (fun t : ℤ => t • B.vec i) (by omega)

end Coordinates

namespace Realization
variable {G : Metric M} (A : Realization G X) (B : Coordinates M)

theorem coord_real (f : X →ₗ[ℝ] ℝ) :
    f = ∑ i, f (A.e (B.vec i)) • A.ext (B.row i) := by
  let l := ∑ i, f (A.e (B.vec i)) • A.ext (B.row i)
  ext x
  refine Submodule.span_induction (p := fun u _ => f u = l u) ?_ ?_ ?_ ?_ (A.spans x)
  · rintro _ ⟨m,rfl⟩
    unfold l
    conv_lhs => rw [B.expansion m]
    simp only [map_sum,map_zsmul,map_smul,← Int.cast_smul_eq_zsmul ℝ,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,A.row]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp
  · intro a b _ _ ha hb; rw [map_add,map_add,ha,hb]
  · intro t b _ hb; rw [map_smul,map_smul,hb]

def approxRow (f : X →ₗ[ℝ] ℝ) (t : ℝ) : M →+ ℤ :=
  ∑ i, ⌊t*f (A.e (B.vec i))⌋ • B.row i

def price (x : X) : ℝ :=
  ∑ i, |A.ext (B.row i) x|

theorem approx_bound (f : X →ₗ[ℝ] ℝ) (x : X) (t : ℝ) :
    |A.ext (A.approxRow B f t) x - t*f x| ≤ A.price B x := by
  let c := fun i => f (A.e (B.vec i))
  have he : f x = ∑ i, c i * A.ext (B.row i) x := by
    conv_lhs => rw [A.coord_real B f]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, c]
  rw [he,approxRow,map_sum,LinearMap.sum_apply,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ,LinearMap.smul_apply,smul_eq_mul,
    ← mul_assoc,← sub_mul,abs_mul]
  have h : |(⌊t*c i⌋:ℝ) - t*c i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (t*c i),Int.lt_floor_add_one (t*c i)]
  exact mul_le_of_le_one_left (abs_nonneg _) h

def oddApprox (p : M →+ ℤ) (f : X →ₗ[ℝ] ℝ) (t : ℝ) :=
  p + (2:ℤ) • A.approxRow B f t

theorem odd_approx {z : M} {p : M →+ ℤ} (hp : ∃ k : ℤ, p z = 2*k+1)
    (f : X →ₗ[ℝ] ℝ) (t : ℝ) :
    A.oddOn z (A.ext (A.oddApprox B p f t)) := by
  obtain ⟨k,hk⟩ := hp
  refine ⟨_,⟨k + A.approxRow B f t z,?_⟩,rfl⟩
  change p z + 2*A.approxRow B f t z = _
  rw [hk]; ring

theorem odd_bound (p : M →+ ℤ) (f : X →ₗ[ℝ] ℝ) (x : X) (t : ℝ) :
    |A.ext (A.oddApprox B p f t) x - (2*t)*f x| ≤ |A.ext p x|+2*A.price B x := by
  have he : A.ext (A.oddApprox B p f t) x - (2*t)*f x =
      A.ext p x + 2*(A.ext (A.approxRow B f t) x - t*f x) := by
    rw [oddApprox,map_add,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,Int.cast_ofNat]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (A.approx_bound B f x t) (by norm_num))

end Realization
end Oda.Parity.Selling
