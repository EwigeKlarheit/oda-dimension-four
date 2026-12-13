import K118

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- An old direction with zero costs. H is the top s-height of the first
t-section, n the length of the s-edge at t=0. -/
structure Awning (S:Smooth V I) (v w:V) (i j h k g:I) (H n c d':ℤ) : Prop where
  base : S.Board v i j h k
  north : S.Board w i g h k
  pos : 1≤n
  tall : 2≤H
  high (x:L4) : S.sl g x=n+(H-n)*S.sl i x-S.sl j x+c*S.sl h x+d'*S.sl k x

theorem Board.awning (M:S.Board v i j h k) (P : S.Pos i j h k 1 2 0 0) :
    ∃ w g H n c d', S.Awning v w i j h k g H n c d' := by
  obtain ⟨w,n,g,hn,N,_,hg,hs,_⟩ := M.next_j
  let H:=n+S.speed v (S.row g) i
  let c:=S.speed v (S.row g) h
  let d':=S.speed v (S.row g) k
  have he (x:L4) : S.sl g x=n+(H-n)*S.sl i x-S.sl j x+c*S.sl h x+d'*S.sl k x := by
    rw [M.row_sl,hg,hs];unfold H c d';ring
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := P
  have hU := (S.sl_iff _).mp hx g
  rw [he,hi,hj,hh,hk,mul_one,mul_zero,mul_zero] at hU
  exact ⟨w,g,H,n,c,d',M,N,hn,by omega,he⟩

end Oda.Concrete.Smooth

