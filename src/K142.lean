import K141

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
variable (B:S.Bend v w i j h k g l r a 1 c d')
include B
theorem twisted (hr:2≤r) (hd:d'=r-1) (P:S.Pos i j h k 1 2 0 n) (hn:2≤n) :
    S.Pos i j h k 2 1 0 3 := by
  obtain ⟨u,M,_⟩:=B.bottom
  have he (x:L4) : S.sl g x=1-S.sl j x-S.sl k x+r*S.sl l x+(c-r*a)*S.sl h x := by
    rw [B.high,B.side,hd];ring
  have N:S.Board u j k l h := M.switch.swap.rotate.swap
  have G:S.Board w g k l h := B.top.switch.swap.rotate.swap
  have hv : S.level g u=1 := by
    change S.sl g u.val=1
    rw [he,show S.sl j u.val=0 from M.j0,show S.sl k u.val=0 from M.k0,
      show S.sl l u.val=0 from M.i0,show S.sl h u.val=0 from M.h0];ring
  have hs : S.sl g (S.firstSite u k)=0 := by
    rw [he,S.first_kept N.i0 N.ij,S.first_main N.j0,S.first_kept N.h0 N.jh.symm,
      S.first_kept N.k0 N.jk.symm];ring
  obtain ⟨u',U,hk',_⟩ := N.switch.adjacent hv hs
  have T:S.Triangle u w u' j k g l h 1 r (c-r*a) :=
    ⟨N,G,U.switch,B.second,hk',he⟩
  obtain ⟨x,hi,hj,hh,hk⟩ := B.base.site 2 1 0 3
  have hl : S.sl l x=2 := by rw [B.side,hi,hh,hk];ring
  have hg : 0<S.sl g x := by rw [he,hj,hk,hl,hh,mul_zero];omega
  obtain ⟨y,hy,yi,_,yh,yk⟩ := P
  have yl : 2≤S.sl l y := by rw [B.side,yi,yh,yk,mul_zero];omega
  refine ⟨x,N.roll.high_strict hl hh ?_ hy yl yh,hi,hj,hh,hk⟩
  intro e eh
  rcases T.brim eh with rfl|rfl|rfl <;> omega
end Bend

end Oda.Concrete.Smooth

