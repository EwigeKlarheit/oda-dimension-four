import K18

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem short_corner (hn : ¬ S.Pos i j h k 1 1 0 0)
    (hp : S.Pos i j h k m n 0 0) : m+n≤1 := by
  obtain ⟨g,c,d',u,w,T⟩ := M.triangle_of_missing hn
  have := T.bound hp;rw [mul_zero,mul_zero] at this;omega

theorem long_corner (he : 2≤m+n) (hp : S.Pos i j h k m n 0 0) :
    S.Pos i j h k 1 1 0 0 := by
  by_contra! hn;have := M.short_corner hn hp;omega

theorem adjacent (he : S.level g v=1) (hs : S.sl g (S.firstSite v i)=0) :
    ∃ w : V, S.Board w g j h k ∧ S.level i w=1 ∧ w.val=S.firstSite v i := by
  obtain ⟨w,m,l,hm,N,hi,_,_,hw⟩ := M.switch.next_j
  have hv : S.row g (S.step v i)=1 := by
    rw [firstSite,S.sl_add,show S.sl g v.val=1 from he] at hs;omega
  have hp : 0≤S.sl g w.val := sub_nonneg.mpr (S.on_vertex _ _)
  rw [hw,S.sl_shift,show S.sl g v.val=1 from he,hv] at hp
  have hm' : m=1 := by omega
  subst hm';rw [one_smul] at hw
  have hf (r) (hr : S.level r v=0) : g≠r := by rintro rfl;omega
  have hg : S.level g w=0 := by change S.sl g w.val=0; rw [hw];exact hs
  exact ⟨w,⟨hg,N.i0,N.h0,N.k0,hf _ M.j0,hf _ M.h0,hf _ M.k0,N.ih,N.ik,N.hk⟩,hi,hw⟩

theorem vertical (ht : S.level g v=1) (hs : S.sl g (S.firstSite v i)=0)
    (he : 1≤S.sl g (S.firstSite v j)) : S.Pos g j h k 1 1 0 0 := by
  obtain ⟨w,N,hi,_⟩ := M.adjacent ht hs
  exact N.long_corner (m:=S.sl g (S.firstSite v j)) (n:=1) (by omega)
    ⟨_,S.unit_site v j,rfl,S.first_main M.j0,S.first_kept M.h0 M.jh.symm,
      S.first_kept M.k0 M.jk.symm⟩

end Board

end Oda.Concrete.Smooth

