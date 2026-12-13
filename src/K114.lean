import K113

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Shelf (S:Smooth V I) (v u w:V) (i j h k g l:I) (H n a b c d':ℤ) : Prop where
  top : S.FlatTop v u i j h k g c d'
  edge : S.Board w l j h k
  height : 2≤H
  side (x:L4) : S.sl l x=H+n*(S.sl j x-1)-S.sl i x+a*S.sl h x+b*S.sl k x
  rim {e:I} : S.brim h k e → e=i ∨ e=j ∨ e=g ∨ e=l

theorem FlatTop.shelf (F:S.FlatTop v y₁ i j h k g c d') :
    ∃ w l H n a b,S.Shelf v y₁ w i j h k g l H n a b c d' := by
  obtain ⟨y,H,l,_,Q,_,hl,hs,_⟩ := F.north.switch.next_j
  let n := -(S.speed y₁ (S.row l) g)
  let a := S.speed y₁ (S.row l) h - n*c
  let b := S.speed y₁ (S.row l) k - n*d'
  have side (x:L4) : S.sl l x=H+n*(S.sl j x-1)-S.sl i x+a*S.sl h x+b*S.sl k x := by
    rw [F.north.row_sl,hl,hs,F.plane];unfold a b n;ring
  have high : 2≤H := by
    obtain ⟨x,hx,hi,hj,hh,hk⟩ := F.edge
    have h₁ := (S.sl_iff _).mp hx l
    rw [side,hi,hj,hh,hk,sub_self,mul_zero,mul_zero,mul_zero] at h₁;omega
  have hj : S.level j y=1 := by
    have E := F.plane y.val
    rw [show S.sl g y.val=0 from Q.i0,show S.sl h y.val=0 from Q.h0,
      show S.sl k y.val=0 from Q.k0,mul_zero,mul_zero] at E
    change S.sl j y.val=1;omega
  have ht : S.sl j (S.firstSite y g)=0 := by
    have E := F.plane (S.firstSite y g)
    rw [S.first_main Q.i0,S.first_kept Q.h0 Q.ih.symm,S.first_kept Q.k0 Q.ik.symm,
      mul_zero,mul_zero] at E
    omega
  obtain ⟨w,N,_,_⟩ := Q.adjacent hj ht
  have quad : S.Quad v y₁ w y j i h k l g 1 (H-n) n :=
    ⟨F.base.switch,F.north.switch,N,Q,zero_lt_one,
      fun x hh hk=>by rw [F.plane,hh,hk];ring,fun x hh hk=>by rw [side,hh,hk];ring⟩
  refine ⟨w,l,H,n,a,b,F,N.switch,high,side,?_⟩
  intro e he
  rcases quad.brim he with rfl|rfl|rfl|rfl <;> tauto

end Oda.Concrete.Smooth

