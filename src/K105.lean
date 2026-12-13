import K104

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Pier (S:Smooth V I) (z:L4) (v w:V) (i j h k g l:I) (r n a b c d':ℤ) : Prop where
  near : S.Near z i j
  base : S.Board v i j h k
  edge : S.Board w l j h k
  rim {u:I} : S.brim h k u → u=i ∨ u=j ∨ u=g ∨ u=l
  high (x:L4) : S.sl g x=1+r*(1-S.sl i x)-S.sl j x+c*S.sl h x+d'*S.sl k x
  side (x:L4) : S.sl l x=1+b+n*(S.sl j x-1)-S.sl i x+a*S.sl h x-b*S.sl k x
  vertical : 0≤r
  pos : 1≤a
  steep : 1≤c
  rear : 1≤d'
  major : r≤c
  slope : -1≤c-r*a
  range : 0≤n ∧ n≤1 ∧ n≤b
  branch : b=0 ∨ r=0
  excess : 2≤b → n=0

namespace Pier
variable (P:S.Pier z v w i j h k g l r n a b c d')
include P

omit [Fintype I] in
theorem depth : b*(S.D z k-2)+4-n≤a*S.D z h := by
  have he := P.side (z-0)
  simp only [sl_sub] at he
  rw [P.near.wi,P.near.wj] at he
  linarith only [he,P.side 0,P.near.high l]

omit [Fintype I] in
theorem zero (hb:b=0) : n=0 ∧ S.D z l+1=a*S.D z h := by
  have he := P.side (z-0)
  simp only [sl_sub] at he
  have hn : n=0 := by have := P.range;omega
  rw [P.near.wi,hb,hn] at he
  have hp := P.side 0
  rw [hb,hn] at hp
  exact ⟨hn,by linarith only [he,hp]⟩

omit [Fintype I] in
theorem levels (hi:S.sl i x=2) (hj:S.sl j x=1) (hh:S.sl h x=t) (hk:S.sl k x=s) :
    S.sl l x=a*t-b*(s-1)-1 ∧ S.sl g x=c*t+d'*s-r := by
  rw [P.side,P.high,hi,hj,hh,hk]
  constructor <;> ring

omit [Fintype I] in
theorem sides {u:I} (hu:S.brim h k u) (hi:0≤S.sl i x) (hj:0≤S.sl j x)
    (hg:0≤S.sl g x) (hl:0≤S.sl l x) : 0≤S.sl u x := by
  rcases P.rim hu with rfl|rfl|rfl|rfl <;> assumption

end Pier

end Oda.Concrete.Smooth

