import K25

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Gate
variable {e : ℤ} (G : S.Gate v y₁ w i j h k g l r m e a b c d')
include G

omit [Fintype I] in
theorem reach_j : S.level j w=1+r*(1-m) := by
  have hx := G.high w.val
  rw [show S.sl g w.val=0 from G.top.j0,show S.sl h w.val=0 from G.top.h0,
    show S.sl k w.val=0 from G.top.k0,show S.sl i w.val=m from G.reach,mul_zero,mul_zero] at hx
  change S.sl j w.val=1+r*(1-m);omega

omit [Fintype I] in
theorem edge : S.Pos i j h k m (1+r*(1-m)) 0 0 :=
  ⟨w,one_site.mpr (vertex w),G.reach,G.reach_j,G.top.h0,G.top.k0⟩

theorem thin (hm : m=1) :
    S.Bend v w i j h k g l r a b c d' ∨ S.Bend v w j i h k l g e c d' (a+e*c) (b+e*d') := by
  by_cases he : e=0
  · exact .inl ⟨G.base,G.top,G.rate,G.high,fun x=> by rw [G.side,he,hm];ring⟩
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := G.base.unit
  have hv := (S.sl_iff _).mp hx l
  rw [G.side,G.high,hi,hj,hh,hk,hm] at hv
  simp only [sub_self,sub_zero,mul_zero,add_zero,zero_add,mul_one] at hv
  obtain ⟨u,hu,hg,hl,hu₁,hu₂⟩ := G.top.switch.unit
  have ha := G.side u
  have hb := G.high u
  rw [hl,hg,hu₁,hu₂,hm,mul_one,mul_zero,mul_zero] at ha
  rw [hg,hu₁,hu₂,mul_zero,mul_zero,show 1-S.sl i u= -e by omega,mul_neg] at hb
  have hr := G.rate;have := (S.sl_iff _).mp hu j
  have hf : r=0 := by
    by_contra! hn
    linarith [mul_pos (show 0<r by omega) (show 0<e by omega)]
  refine .inr ⟨G.base.switch,G.top.switch,by omega,fun y=>?_,fun y=>?_⟩
  · rw [G.side,G.high,hf,hm];ring
  rw [G.high,hf];ring

end Gate

end Oda.Concrete.Smooth

