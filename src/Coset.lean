import Realize

noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]
  {a b c : M} {G : Metric M} (A : Realization G X) (H : Basis3 a b c)

def component (j : Fin 3) : M →+ ℤ :=
  AddMonoidHom.mk' (fun m => (basis H).symm m j) (by intro x y; simp)

def node : Fin 4 → M →+ ℤ := ![component H 0,component H 1,component H 2,0]

def start : Fin 6 → Fin 4 := ![0,0,1,0,1,2]
def finish : Fin 6 → Fin 4 := ![1,2,2,3,3,3]

def edgeRow (i : Fin 6) : M →+ ℤ := node H (start i) - node H (finish i)

theorem edge_eq (i : Fin 6) (m : M) :
    edgeRow H i m = diff ((basis H).symm m) i := by
  fin_cases i <;> simp [edgeRow,node,start,finish,component,diff]

def theta (z : M) (y : X) (j : Fin 4) : ℝ :=
  (A.ext (node H j) y - (node H j z:ℝ)) / 2

def offset (z : M) (y : X) (t : ℝ) : M :=
  basis H (fun i : Fin 3 => ⌊theta A H z y i.castSucc + t⌋)

theorem node_offset (z : M) (y : X) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t < 1) (j : Fin 4) :
    node H j (offset A H z y t) = ⌊theta A H z y j + t⌋ := by
  have hf : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h₀,h₁⟩
  fin_cases j <;> simp [offset,node,component,theta,hf]

/-- Integral lift with odd total value on (z,1). -/
def liftInt (z : M) (y : X) (i : Fin 6) : ℤ :=
  oddBase (theta A H z y (start i)) (theta A H z y (finish i)) - edgeRow H i z

def lambda (z : M) (y : X) (i : Fin 6) : ℝ :=
  liftValue (theta A H z y (start i)) (theta A H z y (finish i))

theorem odd_at (z : M) (y : X) (i : Fin 6) :
    ∃ k : ℤ, edgeRow H i z + liftInt A H z y i = 2*k+1 := by
  rw [liftInt,add_sub_cancel]
  exact oddBase_odd _ _

theorem lambda_eq (z : M) (y : X) (i : Fin 6) :
    lambda A H z y i = A.ext (edgeRow H i) y + (liftInt A H z y i:ℝ) := by
  unfold lambda liftValue liftInt
  rw [Int.cast_sub]
  unfold edgeRow
  rw [map_sub,LinearMap.sub_apply,AddMonoidHom.sub_apply,Int.cast_sub]
  unfold theta
  ring

theorem shift_kernel (z : M) (y : X) (p : Fin 6 → ℝ) :
    ∃ w : M, (∑ i, p i * (A.ext (edgeRow H i) (A.e (z + (2:ℤ) • w) - y))^2) ≤
             ∑ i, p i * (1 - (lambda A H z y i)^2) := by
  let u i := theta A H z y (start i)
  let v i := theta A H z y (finish i)
  let q i := oddBase (u i) (v i)
  obtain ⟨t,h₀,h₁,h⟩ := shift_exists q u v (lambda A H z y) p
    (fun _ => oddBase_odd _ _) (fun _ => rfl) (fun _ => liftValue_bound _ _)
  refine ⟨offset A H z y t, le_trans (Finset.sum_le_sum ?_) h⟩
  intro i _
  have he : A.ext (edgeRow H i) (A.e (z + (2:ℤ) • offset A H z y t) - y) =
      edge (q i) (u i) (v i) t - lambda A H z y i := by
    rw [map_sub,A.row,two_zsmul,map_add,map_add,Int.cast_add,Int.cast_add,lambda_eq]
    have hm : edgeRow H i (offset A H z y t) = ⌊u i + t⌋ - ⌊v i + t⌋ := by
      rw [edgeRow, AddMonoidHom.sub_apply, node_offset A H z y t h₀ h₁,
        node_offset A H z y t h₀ h₁]
    rw [hm,Int.cast_sub]
    change _ = (q i:ℝ) + 2 * ((⌊u i+t⌋:ℝ) - (⌊v i+t⌋:ℝ)) -
      (A.ext (edgeRow H i) y + ((q i - edgeRow H i z : ℤ):ℝ))
    rw [Int.cast_sub]
    ring
  rw [he]

end Oda.Parity.Selling
