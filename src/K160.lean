import K159

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf
variable {H:ℤ} (R:S.Shelf v y₁ w i j h k g l H n a b c d')
include R
omit [Fintype I] in
theorem fence_cost (hz:S.Near z i j) (J:S.Jam z i j h k H b c d')
    (hd:d'=1) {f:I} {e:ℤ}
    (plane:∀x:L4, S.sl f x=1-(1+c)*S.sl h x-S.sl k x+e*S.sl g x) : 2≤e := by
  have h₁:=R.top.plane (z-0)
  have h₂:=plane (z-0)
  simp only [sl_sub] at h₁ h₂
  rw [hd,hz.wj] at h₁
  have h₃:=R.top.plane 0
  rw [hd] at h₃
  have h₄ : S.D z g= -1+c*S.D z h+S.D z k := by linarith only [h₁,h₃]
  have h₅ : 3≤2-(1+c)*S.D z h-S.D z k+e*S.D z g := by linarith only [h₂,hz.high f,plane 0]
  by_contra! h'
  have hp := mul_nonpos_of_nonpos_of_nonneg (show e-1≤0 by omega)
    (show 0≤S.D z g by have := hz.high g;omega)
  rcases J.weak with he|he <;> rw [he] at h₄ h₅ <;> linarith [hz.high h,hz.high k]
end Shelf

end Oda.Concrete.Smooth

