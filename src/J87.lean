import J86

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Terrace
variable (N : S.Terrace i j t r)
include N

theorem press_unit (M : S.Board v i j h k) {x : L4}
    (hx : x ∈ S.plank i j t r) (hh : S.sl h x=0) (hk : S.sl k x=0)
    {p : R4} (hp : S.faceReal i j t r p)
    (hp' : 0 < (bank S h).r p) (hp'' : (bank S k).r p=0) : S.unitAt i j t r h k := by
  have he (y : L4) (hy : y ∈ S.plank i j t r) : 0 ≤ (bank S k).s y := by
    rw [bank_int];exact (S.sl_iff _).mp hy.1 k
  obtain ⟨y,hy,hy₀,hm⟩ := N.side hp he hp'' (extend (bank S h).n)
  apply M.release hx hy hh hk _ (by rw [bank_int] at hy₀;exact hy₀)
  have hu : (0:ℝ)<(bank S h).s y := by
    rw [← Row.at_int]
    exact hp'.trans_le (add_le_add_right hm _)
  rw [bank_int] at hu
  exact Int.add_one_le_iff.mpr (by exact_mod_cast hu)

end Terrace

end Oda.Concrete.Smooth

