import K188

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r 1 0 (r-1) 0)
include B
theorem terminal_width (F:S.Final i j) {f:I} {A C E R:ℤ}
    (fh:f≠h) (W:∀x:L4, S.sl k x+S.sl f x=A+C*S.sl j x+E*S.sl l x+R*S.sl h x)
    (H:∀e, S.brim l h e → e=j ∨ e=k ∨ e=f ∨ e=g) : A-R≤0 ∨ A+2*C-R≤0 := by
  by_contra! hn
  apply B.paired_end F
  intro u hh hl e he hne
  have hj:=S.level_nonneg j u
  have hg:=S.level_nonneg g u
  have hw:S.level j u+S.level g u=1 := by
    change S.sl j u.val+S.sl g u.val=1
    rw [B.end_formula,show S.sl l u.val=0 from hl,show S.sl h u.val=0 from hh];ring
  let d:=S.warp h u
  have ht:S.sl j d+S.sl g d=2 := by
    rw [B.end_formula,show S.sl l d=0 from warp_hold hl B.top.ih,
      show S.sl h d= -1 from warp_zero hh];ring
  have h₁:S.level j u=0 → S.sl j d=0 := fun h'=>warp_hold h' B.base.jh
  have h₂:S.level g u=0 → S.sl g d=0 := fun h'=>warp_hold h' B.top.jh
  have h₃:0<S.sl k d+S.sl f d := by
    rw [W,show S.sl l d=0 from warp_hold hl B.top.ih,
      show S.sl h d= -1 from warp_zero hh,mul_zero,mul_neg_one]
    by_cases h:S.level j u=0
    · rw [h₁ h,mul_zero];omega
    have := h₂ (by omega)
    rw [show S.sl j d=2 by omega];omega
  have ha:=B.trapezoid_active hh hl H
  change 0<S.sl e d
  rcases H _ he with rfl|rfl|rfl|rfl
  · have := h₂ (by omega);omega
  · have : S.sl f d=0:=warp_hold (ha.resolve_left hne) fh;omega
  · have : S.sl k d=0:=warp_hold (ha.resolve_right hne) B.base.hk.symm;omega
  have := h₁ (by omega);omega
end Bend

end Oda.Concrete.Smooth

