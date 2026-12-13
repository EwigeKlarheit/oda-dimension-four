import L12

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

def Flank (S:Smooth V I) (i j:I) :=
  i≠j ∧ ∃v:V, S.level i v=0 ∧ S.level j v=0
namespace Board
variable (M : S.Board v i j h k)
include M

omit [Fintype I] in
theorem flank : S.Flank i j := ⟨M.ij,v,M.i0,M.j0⟩

theorem flank_pos (hi:S.D z i=1) (hd:∀l,0≤S.D z l) (hn:¬Split V z) :
    0<S.D z j := by
  by_contra! h'
  exact hn (M.coast_zero hi (h'.antisymm (hd j)) hd).split

theorem narrow (hi:S.D z i=1) (hd:∀l,0≤S.D z l) (hn:¬Split V z)
    (hc:¬S.climb j (fun e=>e=i)) : S.Pos i j h k 1 (S.D z j) 0 0 := by
  have hlim (x:L4) (hx:Site V 1 x) (h:S.sl i x=0) : S.sl j x≤1 := by
    by_contra! h'
    exact hc ⟨x,hx,by omega,by rintro _ rfl;exact h⟩
  obtain ⟨w,n,g,hn',N,hj,hg,hs,_⟩:=M.next_j
  have n₁:n=1:=by
    have H:=hlim w (one_site.mpr (vertex w)) N.i0
    change S.level j w≤1 at H; omega
  let a:=S.speed v (S.row g) i
  let c:=S.speed v (S.row g) h
  let b:=S.speed v (S.row g) k
  have plane (x:L4) : S.sl g x=1+a*S.sl i x-S.sl j x+c*S.sl h x+b*S.sl k x:=by
    rw [M.row_sl,hg,n₁,hs];unfold a c b; ring
  have hc':c≤0:=by
    obtain ⟨x,hx,xh,xg,xi,xk⟩:=N.diagonal.unit
    have he:=plane x
    rw [xi,xh,xk,xg,mul_zero,mul_one,mul_zero] at he
    have := hlim _ hx xi;omega
  have hb:b≤0:=by
    obtain ⟨x,hx,xk,xg,xi,xh⟩:=N.swap.diagonal.unit
    have he:=plane x
    rw [xi,xh,xk,xg,mul_zero,mul_one,mul_zero] at he
    have := hlim _ hx xi;omega
  have htop:S.D z j ≤ 1+a:=by
    have he:=plane (z-0)
    simp only [sl_sub] at he
    rw [hi] at he
    linarith only [he,plane 0,N.flank_pos hi hd hn,
      mul_nonpos_of_nonpos_of_nonneg hc' (hd h),mul_nonpos_of_nonpos_of_nonneg hb (hd k)]
  obtain ⟨x,hx,xi,xg,xh,xk⟩:=N.unit
  have he:=plane x
  rw [xi,xh,xk,xg,mul_one,mul_zero,mul_zero] at he
  exact M.along_j M.unit ⟨x,hx,xi,rfl,xh,xk⟩ (hd j) (by omega)

end Board

end Oda.Concrete.Smooth

