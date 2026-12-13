import L57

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

structure Shelter (S:Smooth V I) (v w:V) (i j h k l:I) (n a b e:ℤ) : Prop where
  base : S.Board v i j h k
  top : S.Board w i j l k
  width : 1≤n
  slope : S.level l v=n ∧ S.speed v (S.row l) i=a ∧ S.speed v (S.row l) j=b ∧
    S.speed v (S.row l) h= -1 ∧ S.speed v (S.row l) k=e

theorem Board.shelter (M:S.Board v i j h k) :
    ∃w:V,∃l n a b e,S.Shelter v w i j h k l n a b e:=by
  obtain ⟨w,n,l,hn,N,_,hl,hh,_⟩:=M.rotate.swap.next_j
  exact ⟨w,l,n,_,_,_,M,N.rotate.swap,hn,hl,rfl,rfl,hh,rfl⟩

namespace Shelter
variable (U:S.Shelter v w i j h k l n a b e)
include U

theorem eq (x:L4):S.sl l x=n+a*S.sl i x+b*S.sl j x-S.sl h x+e*S.sl k x:=by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=U.slope
  rw [U.base.row_sl,h₀,h₁,h₂,h₃,h₄];ring

theorem sum (p:R4):S.pack p l=2*n+a*S.pack p i+b*S.pack p j-S.pack p h+e*S.pack p k:=by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=U.slope
  rw [U.base.slack_four,h₀,h₁,h₂,h₃,h₄];ring

theorem upper (Q:S.Pos i j l k t s 0 r) :
    S.Pos i j h k t s (n+a*t+b*s+e*r) r:=by
  obtain ⟨x,hx,rfl,rfl,h₀,rfl⟩:=Q
  exact ⟨x,hx,rfl,rfl,by linarith only [h₀,U.eq x],rfl⟩

theorem lower (Q:S.Pos i j h k t s r f) : r≤n+a*t+b*s+e*f:=by
  obtain ⟨x,hx,rfl,rfl,rfl,rfl⟩:=Q
  linarith only [(S.sl_iff _).mp hx l,U.eq x]

end Shelter

end Oda.Concrete.Smooth

