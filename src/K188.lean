import K187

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
theorem trapezoid_size {f:I} {A C E R:ℤ} (fi:f≠i) (fj:f≠j) (fg:f≠g)
    (fk:f≠k) (fl:f≠l) (fh:f≠h)
    (H:∀x:L4, S.sl k x+S.sl f x=A+C*S.sl j x+E*S.sl l x+R*S.sl h x) :
    1≤A+C ∧ 1≤A+E ∧ 1≤A+C*(1+r)+E := by
  obtain ⟨u,N,h₁⟩:=B.north
  have h₂:=B.top.nonside fl fg fh fk
  have h₃:=B.base.nonside fi fj fh fk
  have h₄:=N.nonside fi fg fh fk
  have h₅:=H w.val
  rw [show S.sl j w.val=1 from B.second,show S.sl l w.val=0 from B.top.i0,
    show S.sl k w.val=0 from B.top.k0,show S.sl h w.val=0 from B.top.h0,
    mul_one,mul_zero,mul_zero] at h₅
  have h₆:=H v.val
  rw [B.side,show S.sl j v.val=0 from B.base.j0,show S.sl i v.val=0 from B.base.i0,
    show S.sl k v.val=0 from B.base.k0,show S.sl h v.val=0 from B.base.h0] at h₆
  have h₇:=H u.val
  rw [B.side,show S.sl j u.val=1+r from h₁,show S.sl i u.val=0 from N.i0,
    show S.sl k u.val=0 from N.k0,show S.sl h u.val=0 from N.h0] at h₇
  simp only [mul_zero,sub_zero,add_zero,mul_one] at h₆ h₇
  omega

theorem trapezoid_active {f:I} {u:V} (hh:S.level h u=0) (hl:S.level l u=0)
    (H:∀e, S.brim l h e → e=j ∨ e=k ∨ e=f ∨ e=g) :
    S.level k u=0 ∨ S.level f u=0 := by
  by_contra! hn
  obtain ⟨a,b,N⟩:=board_of B.top.ih hl hh
  have ha:=H a ⟨N.ih.symm,N.jh.symm,u,hl,hh,N.h0⟩
  have hb:=H b ⟨N.ik.symm,N.jk.symm,u,hl,hh,N.k0⟩
  have hj:S.level j u+S.level g u=1 := by
    change S.sl j u.val+S.sl g u.val=1
    rw [B.end_formula,show S.sl l u.val=0 from hl,show S.sl h u.val=0 from hh];ring
  have hc (e) (he:S.level e u=0) (ht:e=j ∨ e=k ∨ e=f ∨ e=g) : e=j ∨ e=g := by
    rcases ht with rfl|rfl|rfl|rfl <;> tauto
  rcases hc a N.h0 ha with rfl|rfl <;> rcases hc b N.k0 hb with e|e <;>
    first | exact N.hk e.symm | rw [←e,N.h0,N.k0] at hj;omega
end Bend

end Oda.Concrete.Smooth

