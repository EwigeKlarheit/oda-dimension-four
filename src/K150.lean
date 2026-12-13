import K149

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
theorem ridge : S.level l y₁=H := by
  have M:=R.top.north
  have hj:=R.top.plane y₁.val
  rw [show S.sl g y₁.val=0 from M.j0,show S.sl h y₁.val=0 from M.h0,
    show S.sl k y₁.val=0 from M.k0,mul_zero,mul_zero] at hj
  change S.sl l y₁.val=H
  rw [R.side,show S.sl i y₁.val=0 from M.i0,show S.sl h y₁.val=0 from M.h0,
    show S.sl k y₁.val=0 from M.k0,show S.sl j y₁.val=1 by omega];ring

theorem left : 0≤H-n+a ∧ 0<H+n*c+a := by
  obtain ⟨x,hx,hh,hj,hi,hk⟩:=R.top.base.diagonal.unit
  have hu := (S.sl_iff _).mp hx l
  rw [R.side,hi,hj,hh,hk] at hu
  have M:=R.top.north
  have hv:= S.step_positive M.h0 (show 2≤S.level l y₁ by rw [R.ridge];exact R.height)
  have hg:=R.top.plane (S.firstSite y₁ h)
  rw [S.first_main M.h0,S.first_kept M.j0 M.jh,S.first_kept M.k0 M.hk.symm,mul_one,mul_zero] at hg
  rw [R.side,S.first_main M.h0,S.first_kept M.i0 M.ih,S.first_kept M.k0 M.hk.symm,
      show S.sl j (S.firstSite y₁ h)-1=c by omega] at hv
  constructor <;> linarith

theorem right {f:I} {e:ℤ} (W:S.Lid k h f e) :
    0≤H-n+a+b*(1+e) ∧ 0≤H+n*(c+d'*(1+e))+a+b*(1+e) ∧
      (n=0 → 2≤H+b → 0<H-n+a+b*(1+e)) := by
  obtain ⟨u,M,hq⟩:=W.bump R.top.base.swap.roll
  obtain ⟨y,N,_⟩:=W.bump R.top.north.swap.roll
  let x:=S.firstSite u h
  have hx := (S.sl_iff _).mp (S.unit_site u h) l
  have hk := W.plane x
  unfold x at hk
  rw [S.first_main M.j0,S.first_kept M.i0 M.ij,mul_one] at hk
  have hu : S.sl l (S.firstSite u h)=H-n+a+b*(1+e) := by
    rw [R.side,S.first_main M.j0,S.first_kept M.h0 M.jh.symm,S.first_kept M.k0 M.jk.symm,
      show S.sl k (S.firstSite u h)=1+e by omega];ring
  change 0≤S.sl l (S.firstSite u h) at hx
  rw [hu] at hx
  refine ⟨hx,?_,?_⟩
  · have hk' := W.plane (S.firstSite y h)
    rw [S.first_main N.j0,S.first_kept N.i0 N.ij,mul_one] at hk'
    have hg:=R.top.plane (S.firstSite y h)
    rw [S.first_main N.j0,S.first_kept N.k0 N.jk.symm,mul_one,
        show S.sl k (S.firstSite y h)=1+e by omega] at hg
    have hv:=(S.sl_iff _).mp (S.unit_site y h) l
    change 0≤S.sl l (S.firstSite y h) at hv
    rw [R.side,S.first_main N.j0,S.first_kept N.h0 N.jh.symm,
      show S.sl j (S.firstSite y h)-1=c+d'*(1+e) by omega,
      show S.sl k (S.firstSite y h)=1+e by omega] at hv
    linarith
  intro hn hb
  rw [←hu];apply S.step_positive M.j0
  change 2≤S.sl l u.val
  rw [R.side,show S.sl i u.val=0 from M.h0,show S.sl h u.val=0 from M.j0,
    show S.sl k u.val=1 from hq,hn];linarith
end Shelf

end Oda.Concrete.Smooth

