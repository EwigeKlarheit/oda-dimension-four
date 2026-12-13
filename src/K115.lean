import K114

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
omit [Fintype I] in
theorem swap : S.Shelf v y₁ w i j k h g l H n b a d' c :=
  ⟨R.top.swap,R.edge.swap,R.height,fun x=>by rw [R.side];ring, fun he=>R.rim he.swap⟩

theorem obtain_unit (ha : 2≤H+a) (hc:1≤c) : S.Pos i j h k 2 1 1 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := R.top.base.site 2 1 1 0
  have hl : 0≤S.sl l x := by rw [R.side,hi,hj,hh,hk,sub_self,mul_zero,mul_one,mul_zero];omega
  have hg : 0≤S.sl g x := by rw [R.top.plane,hj,hh,hk,mul_one,mul_zero];omega
  refine ⟨x,base_low ⟨v,R.top.base.h0,R.top.base.k0⟩ hh hk ?_,hi,hj,hh,hk⟩
  intro e he
  rcases R.rim he with rfl|rfl|rfl|rfl <;> omega

theorem loss (hd:1≤d') (hb:H+b≤1) : H+b=1 ∧ 0≤n ∧ n≤1 := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := (R.top.swap.one hd).swap
  have hs := (S.sl_iff _).mp hx l
  rw [R.side,hi,hj,hh,hk,mul_zero,mul_one] at hs
  obtain ⟨y,hy,hq,hyj,hyl,hyp⟩ := R.edge.swap.diagonal.unit
  have ht := (S.sl_iff _).mp hy i
  rw [R.side,hyj,hyp,hq,mul_zero,mul_one] at hyl
  simp only [show (2:ℤ)-1=1 by decide,show (0:ℤ)-1 = -1 by decide,mul_one,
    mul_neg_one] at hyl hs
  omega
end Shelf

end Oda.Concrete.Smooth

