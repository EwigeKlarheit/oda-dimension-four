import L18

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

omit [Fintype I] in
theorem impossible_wall (hj:S.Flank i j)
    (ht:S.Tall i) (hu:∀ x:L4,S.sl j x+S.sl k x=4-2*S.sl i x) : False := by
  have hne:j≠k:=by
    rintro rfl
    obtain ⟨_,v,hi,hj⟩:=hj
    have H:=hu v
    rw [show S.sl i v=0 from hi,show S.sl j v=0 from hj] at H
    omega
  obtain ⟨u,he⟩:=ht
  have h₁:=hu u
  have h₂:S.sl j u=0 ∧ S.sl k u=0:=by
    change 2≤S.sl i u at he
    have hg:= (S.sl_iff u).mp (one_site.mpr (vertex u))
    have := hg j;have := hg k;omega
  have h₃:=hu (u.val + S.step u j)
  rw [S.sl_add,S.sl_add,S.coeff_unit h₂.1,S.coeff_zero h₂.2 hne.symm] at h₃
  omega

end Oda.Concrete.Smooth

