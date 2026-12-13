import K88

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem cap (hu:¬S.climb i (fun l=>l=j))
    (hx:Site V 1 x) (hx₁:S.sl i x=1) (hx₂:S.sl j x=0) (hx₃:0<S.sl h x)
    (hy:Site V 1 y) (hy₁:S.sl i y=1) (hy₂:S.sl j y=0) (hy₃:0<S.sl k y) :
    ∃ w g e,S.Board w g j h k ∧ S.Lid i j g e := by
  obtain ⟨w,n,g,hn,N,hi,hg,hg',_⟩ := M.switch.next_j
  have up (d) (hd:Site V 1 d) (hj:S.sl j d=0) : S.sl i d≤1 := by
    by_contra! h
    exact hu ⟨d,hd,show 2≤S.sl i d by omega,fun _ e=>e.symm ▸ hj⟩
  have h₁ := up w.val (one_site.mpr (vertex w)) N.i0
  have he : n=1 := by change S.sl i w.val=n at hi;omega
  let A:=S.speed v (S.row g) h
  let B:=S.speed v (S.row g) k
  let E:=S.speed v (S.row g) j
  have plane (d) : S.sl g d=1-S.sl i d+E*S.sl j d+A*S.sl h d+B*S.sl k d := by
    rw [M.row_sl,hg,hg',he];unfold E A B;ring
  have left : A≤0 := by
    obtain ⟨d,hd,hh,hg,hj,hk⟩ := N.diagonal.unit
    have hz := plane d;rw [hh,hg,hj,hk,mul_one,mul_zero,mul_zero] at hz
    have := up _ hd hj;omega
  have right : B≤0 := by
    obtain ⟨d,hd,hk,hg,hj,hh⟩ := N.swap.diagonal.unit
    have hz := plane d;rw [hh,hg,hj,hk,mul_one,mul_zero,mul_zero] at hz
    have := up _ hd hj;omega
  have he' (d) (hd:Site V 1 d) (hi:S.sl i d=1) (hj:S.sl j d=0) :
      A*S.sl h d=0 ∧ B*S.sl k d=0 := by
    have ha := mul_nonpos_of_nonpos_of_nonneg left ((S.sl_iff _).mp hd h)
    have hb := mul_nonpos_of_nonpos_of_nonneg right ((S.sl_iff _).mp hd k)
    have := (S.sl_iff _).mp hd g;rw [plane,hi,hj,mul_zero] at this;omega
  have ha := (mul_eq_zero.mp (he' x hx hx₁ hx₂).1).resolve_right hx₃.ne'
  have hb := (mul_eq_zero.mp (he' y hy hy₁ hy₂).2).resolve_right hy₃.ne'
  exact ⟨w,g,E,N.switch,N.ij.symm,fun d=>by rw [plane,ha,hb];ring⟩

end Board

end Oda.Concrete.Smooth

