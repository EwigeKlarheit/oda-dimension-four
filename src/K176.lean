import K175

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
variable (B:S.Bend v w i j h k g l r a b c d')
include B
theorem cap_bound {f:I} (W:S.Lid h k f n) : r*a≤c := by
  obtain ⟨u,U,hu⟩:=W.bump B.top.roll
  have hjf:j≠f := by
    rintro rfl
    have := W.height B.base.h0 B.base.k0;have := B.base.j0;omega
  have hjg:j≠g := by
    rintro rfl
    have := B.second;have := B.top.j0;omega
  have hjl:j≠l := by
    rintro rfl
    have := B.second;have := B.top.i0;omega
  have hp:=U.nonside hjf B.base.jk hjl hjg
  change 0<S.sl j u.val at hp
  rw [B.fromTop,show S.sl g u.val=0 from U.k0,show S.sl l u.val=0 from U.h0,
    show S.sl h u.val=1 from hu,show S.sl k u.val=0 from U.j0,mul_zero,mul_one,mul_zero] at hp
  omega

theorem minus_bound (hb:b= -1) : -r≤d' := by
  have hl : S.level l v=1 := by
    change S.sl l v.val=1
    rw [B.side,show S.sl i v.val=0 from B.base.i0,show S.sl h v.val=0 from B.base.h0,
      show S.sl k v.val=0 from B.base.k0];ring
  have hk : S.sl l (S.firstSite v k)=0 := by
    rw [B.side,S.first_kept B.base.i0 B.base.ik,S.first_kept B.base.h0 B.base.hk,
      S.first_main B.base.k0,hb];ring
  obtain ⟨u,U,hu,_⟩:=B.base.swap.diagonal.swap.adjacent hl hk
  obtain ⟨t,N,_⟩:=B.north
  have hgj:g≠j := by
    rintro rfl
    have := B.second;have := B.top.j0;omega
  have hp:=U.nonside B.top.ij.symm hgj N.jh N.ij.symm
  change 0<S.sl g u.val at hp
  rw [B.high,show S.sl j u.val=0 from U.j0,show S.sl i u.val=0 from U.k0,
      show S.sl h u.val=0 from U.h0,show S.sl k u.val=1 from hu,sub_zero,sub_zero,mul_one,mul_zero,mul_one] at hp
  omega
end Bend

end Oda.Concrete.Smooth

