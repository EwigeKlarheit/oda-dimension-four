import K115

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Shelf
variable {H:ℤ} (R:S.Shelf v y₁ w i j h k g l H n a b c d')
include R
theorem low (hb:H+b=1) (hn:n=1) : H=2 := by
  have hp := R.height
  have ht : S.level l v=H-1 := by
    change S.sl l v.val=H-1
    have M := R.top.base
    rw [R.side,show S.sl i v.val=0 from M.i0, show S.sl j v.val=0 from M.j0,
      show S.sl h v.val=0 from M.h0,show S.sl k v.val=0 from M.k0, hn];ring
  obtain ⟨u,N,e,hN,Q,hk,he,_,_⟩ := R.top.base.roll.next_j
  have hl := R.side u.val
  rw [show S.sl i u.val=0 from Q.h0,show S.sl j u.val=0 from Q.k0,
    show S.sl h u.val=0 from Q.i0,show S.sl k u.val=N from hk,hn,mul_zero] at hl
  change S.level l u = _ at hl
  have hm : 0 ≤ S.level l u := sub_nonneg.mpr (S.on_vertex l u)
  have h₁ : N=1 := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos (show b<0 by omega) (show 0<N-1 by omega)]
  rw [h₁,mul_one] at hl
  rcases Q.all_rows (show S.level l u=0 by omega) with rfl|rfl|rfl|rfl
  · have := R.top.base.h0;omega
  · omega
  · have := R.top.base.i0;omega
  have := R.top.base.j0;omega
end Shelf

end Oda.Concrete.Smooth

