import K24

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Gate (S : Smooth V I) (v u w : V) (i j h k g l : I) (r m e a b c d' : ℤ) : Prop where
  base : S.Board v i j h k
  north : S.Board u i g h k
  top : S.Board w l g h k
  rate : 0≤r
  length : 1≤m
  reach : S.level i w=m
  high (x : L4) : S.sl g x=1+r*(1-S.sl i x)-S.sl j x+c*S.sl h x+d'*S.sl k x
  side (x : L4) : S.sl l x=m-S.sl i x+e*S.sl g x+a*S.sl h x+b*S.sl k x

namespace Board
variable (M : S.Board v i j h k)
include M

theorem gate (hp : S.Pos i j h k 1 1 0 0) (hn : ¬ S.Pos i j h k 1 2 0 0) :
    ∃ (u w : V) (g l : I) (r m e a b c d' : ℤ), S.Gate v u w i j h k g l r m e a b c d' := by
  obtain ⟨u,g,n,c,d',hn',N,hj,_,_,hf⟩ := M.incoming hp hn
  obtain ⟨w,m,l,hm,Q,hi,hl,hs,_⟩ := N.switch.next_j
  refine ⟨u,w,g,l,n-1,m,S.speed u (S.row l) g,S.speed u (S.row l) h,S.speed u (S.row l) k,c,d',
    M,N,Q.switch,by omega,hm,hi,fun x => ?_,fun x => ?_⟩
  · rw [hf];ring
  rw [N.row_sl,hl,hs];ring

end Board

end Oda.Concrete.Smooth

