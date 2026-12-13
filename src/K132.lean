import K131

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k 1 0 1)
include T
theorem third_end (F:S.Final i j) (P:S.Pos i j h k 1 2 0 2) :
    S.Pos i j h k 1 2 1 2 := by
  classical
  let U : Finset I := {i,j,g}
  have M := T.base;have N := T.north;have E := T.east
  have L:S.Collar k U := by
    constructor
    · simp [U,M.ik.symm,M.jk.symm,N.jk.symm]
    intro x
    simp [U,M.ij,N.ij,E.ij.symm,T.plane];ring
  have card : U.card=3 := by simp [U,M.ij,N.ij,E.ij.symm]
  obtain ⟨u,B,l,hB,Q,_,hl,hs,_⟩ := M.rotate.swap.next_j
  have hlg : l≠g := by
    rintro rfl
    have hh:=T.plane u.val
    rw [show S.sl l u.val=0 from Q.j0,show S.sl i u.val=0 from Q.i0,
      show S.sl j u.val=0 from Q.h0,show S.sl k u.val=0 from Q.k0,zero_mul] at hh;omega
  have Z:Ends S k U v u h l :=
    ⟨M.k0,Q.k0,extra_iff.mpr ⟨M.h0,M.hk,by simp [U,M.ih.symm,M.jh.symm,N.jh.symm]⟩,
      extra_iff.mpr ⟨Q.j0,Q.jk,by simp [U,Q.ij.symm,Q.jh,hlg]⟩,by rintro rfl;have:=M.h0;omega⟩
  let a:=S.speed v (S.row l) i
  let b:=S.speed v (S.row l) j
  let e:=S.speed v (S.row l) k
  have he (y:L4) : S.sl h y+S.sl l y=B+a*S.sl i y+b*S.sl j y+e*S.sl k y := by
    rw [M.row_sl l,hl,hs];unfold a b e;ring
  have hv : B≤e := by
    by_contra! hn
    apply F.no_three M.jk L (by simp [U]) card Z
    intro y hy
    have hi:=hy i (by simp [U]);have hj:=hy j (by simp [U]);have hg:=hy g (by simp [U])
    rw [T.plane,hi,hj,zero_mul] at hg
    rw [he,hi,hj,mul_zero,mul_zero,show S.sl k y= -1 by omega,mul_neg_one];omega
  have hi := L.no_ties card Z y₁ E.k0
  have hj := L.no_ties card Z y₂ N.k0
  change 1≤S.sl h y₁.val+S.sl l y₁.val at hi
  change 1≤S.sl h y₂.val+S.sl l y₂.val at hj
  rw [he,show S.sl i y₁.val=1 from T.on_i,show S.sl j y₁.val=0 from E.j0,
    show S.sl k y₁.val=0 from E.k0,mul_one,mul_zero,mul_zero] at hi
  rw [he,show S.sl i y₂.val=0 from N.i0,show S.sl j y₂.val=1 from T.on_j,
    show S.sl k y₂.val=0 from N.k0,mul_zero,mul_one,mul_zero] at hj
  obtain ⟨x,hxi,hxj,hxh,hxk⟩ := M.site 1 2 1 2
  have hxg : S.sl g x=0 := by rw [T.plane,hxi,hxj,hxk];ring
  have hxl : 0<S.sl l x := by
    have := he x;rw [hxi,hxj,hxh,hxk,mul_one] at this;omega
  refine ⟨x,high_criterion (T:=fun q=>q=g) hxk ?_ ?_,hxi,hxj,hxh,hxk⟩
  · obtain ⟨y,hy,hyi,hyj,_,hyk⟩ := P
    refine ⟨y,hy,hyk.ge,fun q hq=>?_⟩
    subst q;rw [T.plane,hyi,hyj,hyk];ring
  intro q hq
  by_cases hu:q∈U
  · simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> exact ⟨by omega,by first|omega|intro; rfl⟩
  obtain ⟨⟨w,hw,hr⟩,hrk⟩ := hq
  rcases L.cover_ends card Z hw (extra_iff.mpr ⟨hr,hrk,hu⟩) with rfl|rfl <;>
    exact ⟨by omega,by omega⟩
end Triangle

end Oda.Concrete.Smooth

