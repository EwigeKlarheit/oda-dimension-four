import K23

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

theorem vertical_unit
    (hw : ∀ x, S.sl i x=1-S.sl g x+a*S.sl h x+b*S.sl k x)
    (ha : 0≤a) : S.Pos g j h k 1 0 1 0 := by
  have hv : S.level g v = 1 := by
    have hc := hw v.val
    rw [show S.sl i v.val=0 from M.i0,show S.sl h v.val=0 from M.h0,
      show S.sl k v.val=0 from M.k0,mul_zero,mul_zero] at hc
    change S.sl g v.val=1;omega
  have hs : S.sl g (S.firstSite v i)=0 := by
    have hc := hw (S.firstSite v i)
    rw [S.first_main M.i0,S.first_kept M.h0 M.ih.symm,
      S.first_kept M.k0 M.ik.symm,mul_zero,mul_zero] at hc;omega
  have ht : 1≤S.sl g (S.firstSite v h) := by
    have hc := hw (S.firstSite v h)
    rw [S.first_kept M.i0 M.ih,S.first_main M.h0,
      S.first_kept M.k0 M.hk.symm,mul_one,mul_zero] at hc;omega
  obtain ⟨x,hx,hg,hh,hj,hk⟩ := M.rotate.swap.vertical hv hs ht
  exact ⟨x,hx,hg,hj,hh,hk⟩

theorem vertical_strip
    (hw : ∀ x, S.sl i x=1-S.sl g x+(-1)*S.sl h x+b*S.sl k x)
    (hm : 0≤m) (hb : m≤b) : S.Pos g j h k 1 0 m 1 := by
  have hp := (M.swap.vertical_unit (g:=g) (a:=b) (b:=-1)
    (fun x => by rw [hw];ring) (by omega)).swap
  have hr : ∀ x, S.sl h x=1-S.sl g x+b*S.sl k x+(-1)*S.sl i x := by
    intro x;rw [hw];ring
  obtain ⟨x,hx,hg,hj,hk,hi⟩ := M.diagonal.swap.vertical_unit hr (by omega)
  have hh := hr x;rw [hg,hk,hi,mul_one,mul_zero] at hh
  obtain ⟨w,N,_,_⟩ := M.adjacent (g:=g) (by
    have hc := hw v.val
    rw [show S.sl i v.val=0 from M.i0,show S.sl h v.val=0 from M.h0,
      show S.sl k v.val=0 from M.k0,mul_zero,mul_zero] at hc
    change S.sl g v.val=1;omega) (by
      have hc := hw (S.firstSite v i)
      rw [S.first_main M.i0,S.first_kept M.h0 M.ih.symm,
        S.first_kept M.k0 M.ik.symm,mul_zero,mul_zero] at hc;omega)
  exact N.along_h hp ⟨x,hx,hg,hj,rfl,hk⟩ hm (by omega)

end Board

end Oda.Concrete.Smooth

