import Deep
import Assembly

/-! A concrete realization over OdaXII's exact lattice. The auxiliary
metric and the odd-row extension are constructed, not postulated. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete
open Oda.Parity Oda.Parity.Selling OdaXII

def basis4 : K4 ≃+ L4 where
  toFun m := Fin.cases m.2 m.1
  invFun m := (fun i => m i.succ,m 0)
  left_inv := by intro m; simp
  right_inv := by intro m; ext i; cases i using Fin.cases <;> simp
  map_add' := by intro a b; ext i; cases i using Fin.cases <;> simp

def embed : L4 →+ R4 where
  toFun := embed4
  map_zero' := by ext; simp [embed4]
  map_add' := Oda.Assembly.add_embed

def gram : R4 →ₗ[ℝ] R4 →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := fun y => ∑ i, x i * y i
    map_add' := by intro a b; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c y
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  }
  map_add' := by intro x y; ext z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c x; ext z; simp [Finset.mul_sum,mul_assoc]

def pair : L4 →+ L4 →+ ℝ where
  toFun x := (gram (embed x)).toAddMonoidHom.comp embed
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem pair_apply (x y : L4) : pair x y = ∑ i, (x i:ℝ) * (y i:ℝ) := rfl

def metric : Selling.Metric L4 where
  g := pair
  symm := by intro x y; simp [pair_apply,mul_comm]
  nn := by intro x; rw [pair_apply]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  discrete := by
    intro R
    obtain ⟨n,hn⟩ := exists_int_gt (R+1)
    apply (Set.Finite.pi (fun _ : Fin 4 => Set.finite_Icc (-n) n)).subset
    intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    change pair x x ≤ R at hx
    rw [pair_apply] at hx
    have ht : (x i:ℝ) * (x i:ℝ) ≤ R :=
      (Finset.single_le_sum (f := fun j => (x j:ℝ) * (x j:ℝ))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hx
    have hb : -(n:ℝ) ≤ x i ∧ (x i:ℝ) ≤ n := by
      constructor <;> nlinarith [sq_nonneg ((x i:ℝ)-1/2),sq_nonneg ((x i:ℝ)+1/2)]
    change -n ≤ x i ∧ x i ≤ n
    exact_mod_cast hb

def unit (i : Fin 4) : L4 := Pi.single i 1

theorem decompose (x : L4) : x = ∑ i, x i • unit i := by
  ext j
  simp [unit,Finset.sum_apply,Pi.single_apply]

def extend : (L4 →+ ℤ) →+ (R4 →ₗ[ℝ] ℝ) where
  toFun p := gram (fun i => (p (unit i):ℝ))
  map_zero' := by
    rw [show (fun i => (((0:L4 →+ ℤ) (unit i)):ℝ)) = (0:R4) by ext; simp,map_zero]
  map_add' := by
    intro p q
    rw [← map_add]
    congr 1
    ext i
    simp

theorem extend_at (p : L4 →+ ℤ) (x : L4) : extend p (embed x) = (p x:ℝ) := by
  change (∑ i, (p (unit i):ℝ) * (x i:ℝ)) = (p x:ℝ)
  conv_rhs => rw [decompose x]
  rw [map_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  simp [mul_comm]

theorem expansion (x : R4) : x = ∑ i, x i • embed (unit i) := by
  ext j
  simp [embed,embed4,unit,Finset.sum_apply,Pi.single_apply]

def standard : Realization metric R4 where
  e := embed
  form := gram
  ext := extend
  agrees := fun _ _ => rfl
  row := extend_at
  spans := by
    intro x
    rw [expansion x]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show embed (unit i) ∈ Set.range embed from ⟨_,rfl⟩)))

end Oda.Concrete

