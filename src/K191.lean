import K190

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
variable (B:S.Bend v w i j h k g l 1 1 0 0 d')
include B
theorem opposed (hd:1≤d') : S.Pos i j h k 2 1 2 1 := by
  obtain ⟨u,N,_⟩:=B.bottom
  have M:=N.diagonal
  have H (d:L4) : S.sl g d=1-S.sl h d-S.sl j d+1*S.sl l d+d'*S.sl k d := by
    rw [B.high,B.side];ring
  have hg:S.level g u=1 := by
    change S.sl g u.val=1
    rw [H,show S.sl h u.val=0 from N.h0,show S.sl j u.val=0 from N.j0,
      show S.sl l u.val=0 from N.i0,show S.sl k u.val=0 from N.k0];ring
  have hg':S.sl g (S.firstSite u h)=0 := by
    rw [H,S.first_main M.i0,S.first_kept M.j0 M.ij.symm,
      S.first_kept M.h0 M.ih.symm,S.first_kept M.k0 M.ik.symm];ring
  obtain ⟨e,E,he,_⟩:=M.adjacent hg hg'
  have T:S.Triangle u e w h j g l k 1 1 d' :=
    ⟨M,E,B.top.diagonal,he,B.second,H⟩
  obtain ⟨v',N',_⟩:=B.north
  obtain ⟨y,hy,yk,yg,yi,yh⟩:=N'.swap.diagonal.unit
  have yl:S.sl l y=1 := by rw [B.side,yi,yh];ring
  obtain ⟨x,hi,hj,hh,hk⟩:=B.base.site 2 1 2 1
  have hl:S.sl l x=1 := by rw [B.side,hi,hh];ring
  have ht:0≤S.sl g x := by rw [H,hh,hj,hl,hk,mul_one,mul_one];omega
  refine ⟨x,base_pair (R:=fun e=>e=g) ⟨u,N.i0,N.k0⟩ N.ik hl hk ?_ hy yl yk
    (fun _ e=>e.symm ▸ yg),hi,hj,hh,hk⟩
  intro f hf
  rcases T.brim hf with rfl|rfl|rfl <;> try omega
  exact ⟨ht,fun _=>rfl⟩
end Bend

end Oda.Concrete.Smooth

