import L41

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

namespace Triangle
variable (T:S.Triangle v y₁ y₂ h k g i j 1 c d')
include T

theorem no_flat (R:S.Outside z i) (hd:d'=0) : False :=by
  have M:=T.base.roll
  obtain ⟨w,n,l,hn,N,hj,hl,hs,_⟩:=M.next_j
  obtain ⟨u,w',b,T'⟩:=T.same_slope hd N
  have he:=T.depth z
  rw [R.one,hd,zero_mul,mul_one] at he
  let m:=min n (S.D z j)
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=
    M.along_j M.at_corner (show S.Pos i j h k 0 n 0 0 from
      ⟨w,one_site.mpr (vertex w),N.i0,hj,N.h0,N.k0⟩) (s:=m)
      (le_min (by omega) (R.nonneg j)) (min_le_left _ _)
  have vc:=T.one_cost (R.nonneg h) (R.nonneg k) (by linarith only [he,T.east.roll.rotate.flank_pos R.one R.nonneg R.miss])
  obtain ⟨y,hy,yh,yk,yi,yl⟩:=T'.one_cost (R.nonneg h) (R.nonneg k)
    (by linarith only [he,T.east.roll.rotate.flank_pos R.one R.nonneg R.miss])
  have ha:S.sl i (z-x)=1:=by rw [sl_sub,xi,R.one];rfl
  have hb:S.sl h (z-x)=S.D z h:=by rw [sl_sub,xh,sub_zero]
  have hc:S.sl k (z-x)=S.D z k:=by rw [sl_sub,xk,sub_zero]
  have xl:S.sl l x=n-m:=by rw [M.row_sl,hl,hs,xi,xj,xh,xk];ring
  have cap:S.sl j (z-x)≤S.sl j y:=by
    rcases le_total (S.D z j) n with e|e
    · rw [sl_sub,xj,show m=S.D z j from min_eq_right e,sub_self]
      exact (S.sl_iff y).mp hy _
    rw [show m=n from min_eq_left e,sub_self] at xl
    have hu:S.sl l (z-x)≥0:=by rw [sl_sub,xl,sub_zero];exact R.nonneg _
    have yf:=M.row_sl l y
    rw [M.row_sl,hs,ha,hb,hc] at hu
    rw [yl,hs,yi,yh,yk] at yf
    linarith only [yf,hu]
  have pos:S.Pos i j h k 1 (S.sl j (z-x)) (S.D z h) (S.D z k) :=
    M.along_j vc.roll_back ⟨_,hy,yi,rfl,yh,yk⟩
      (by rw [sl_sub,xj];exact sub_nonneg.mpr (min_le_right _ _)) cap
  obtain ⟨q,hq,qi,qj,qh,qk⟩:=pos
  exact R.miss ⟨x,q,hx,hq,by rw [M.eq (qi.trans ha.symm) qj (qh.trans hb.symm) (qk.trans hc.symm)]; abel⟩

theorem grows_up (R:S.Outside z i) : 1≤d' :=
  Int.add_one_le_iff.mpr ((T.rising R).lt_of_ne (fun e=>T.no_flat R e.symm))

end Triangle

end Oda.Concrete.Smooth

