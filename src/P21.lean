import P20
import M102

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace Tests39
variable {F : Tone} {D : Set L4}

def step (j : Fin 4) : L4 := Pi.single j 1

def approx (F : Tone) (t : ℝ) : L4 →+ ℤ where
  toFun x := ∑ j, ⌊t*F (step j)⌋ * x j
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
def size (x : L4) := ∑ j : Fin 4, |(x j : ℝ)|

theorem cost (F : Tone) (t : ℝ) (x : L4) :
    |(approx F t x:ℝ)-t*F x| ≤ size x := by
  have he : x = ∑ j, x j • step j := by
    ext i
    simp [Finset.sum_apply,step,Pi.single_apply]
  have hf : F x = ∑ j, F (step j) * (x j:ℝ) := by
    conv_lhs => rw [he]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _=>?_)
    rw [map_zsmul,zsmul_eq_mul,mul_comm]
  change |((∑ j, ⌊t*F (step j)⌋ * x j:ℤ):ℝ) - t * F x| ≤ size x
  rw [hf,Int.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [Int.cast_mul,←mul_assoc]
  change |(⌊t*F (step j)⌋:ℝ)*x j-t*F (step j)*x j| ≤ |(x j:ℝ)|
  rw [←sub_mul,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (t*F (step j)),Int.lt_floor_add_one (t*F (step j))]

theorem strict (hD : D.Finite) (h : ∀ x∈D, 0<F x) :
    ∃ n : L4 →+ ℤ, ∀ x∈D, 0<n x := by
  obtain ⟨u,hu⟩ := (hD.image (fun x => size x / F x)).bddAbove
  refine ⟨approx F (u+1),fun x hx=>?_⟩
  have hv : size x / F x ≤ u := hu ⟨x,hx,rfl⟩
  have hb := (div_lt_iff₀ (h x hx)).mp (hv.trans_lt (lt_add_one _))
  have hh := (abs_le.mp (cost F (u+1) x)).1
  exact Int.cast_pos.mp (by linarith only [hb,hh] : 0 < (approx F (u+1) x:ℝ))

end Tests39

end Oda.Concrete.Smooth
