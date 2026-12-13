import K124

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Awning
variable (R:S.Awning v w i j h k g 2 1 c (-1))
include R

omit [Fintype I] in
theorem exceptional (x:L4) : S.sl g x=1-S.sl j x-S.sl k x+1*S.sl i x+c*S.sl h x :=
  by rw [R.high];ring

theorem tri : ∃ u,S.Triangle v w u j k g i h 1 1 c := by
  have M:S.Board v j k i h:= R.base.switch.swap.rotate.swap
  have N:S.Board w g k i h:= R.north.switch.swap.rotate.swap
  have hv : S.level g v=1 := by
    change S.sl g v.val=1
    rw [R.exceptional,show S.sl j v.val=0 from M.i0,show S.sl k v.val=0 from M.j0,
      show S.sl i v.val=0 from M.h0,show S.sl h v.val=0 from M.k0];ring
  have hs : S.sl g (S.firstSite v k)=0 := by
    rw [R.exceptional,S.first_kept M.i0 M.ij,S.first_main M.j0,S.first_kept M.h0 M.jh.symm,
      S.first_kept M.k0 M.jk.symm];ring
  obtain ⟨u,U,hk,_⟩ := M.switch.adjacent hv hs
  refine ⟨u,M,N,U.switch,?_,hk,R.exceptional⟩
  have hg:=R.exceptional w.val
  rw [show S.sl g w.val=0 from N.i0,show S.sl k w.val=0 from N.j0,
    show S.sl i w.val=0 from N.h0,show S.sl h w.val=0 from N.k0,mul_zero,mul_zero] at hg
  change S.sl j w.val=1;omega

theorem double (W:S.Spring i h l k b) (ht:1≤t) (hu:t≤b) (hc:2≤c*t) :
    S.Pos i j h k 1 2 t 2 := by
  obtain ⟨u,T⟩ := R.tri
  obtain ⟨d,hi,hj,hh,hk⟩ := R.base.site 1 2 t 2
  have hl : 0 < S.sl l d := by rw [W.plane,hi,hh,hk];omega
  have hg : 0 ≤ S.sl g d := by rw [R.exceptional,hi,hj,hh,hk];omega
  refine ⟨d,W.high (R:=fun r=>r=g) hk (by omega) (by omega) hl.le (by omega)
    (by omega) (by omega) ?_ ?_,hi,hj,hh,hk⟩
  · intro e he
    rcases T.brim he with rfl|rfl|rfl
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,by omega⟩
    exact ⟨hg,fun _=>rfl⟩
  obtain ⟨x,hx,hj,hk,hi,hh⟩ := T.north_unit
  exact ⟨x,hx,by omega,fun r he=>by subst r;rw [R.exceptional,hj,hk,hi,hh];ring⟩

end Awning

end Oda.Concrete.Smooth

