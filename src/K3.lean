import K2

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

namespace Pos
omit [Fintype I]

theorem switch (p : S.Pos i j h k t s a b) : S.Pos j i h k s t a b := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=p;exact ⟨x,hx,hj,hi,hh,hk⟩

theorem swap (p : S.Pos i j h k t s a b) : S.Pos i j k h t s b a := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=p;exact ⟨x,hx,hi,hj,hk,hh⟩

theorem diagonal (p : S.Pos i j h k t s a b) : S.Pos h j i k a s t b := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=p;exact ⟨x,hx,hh,hj,hi,hk⟩

theorem nn (p : S.Pos i j h k t s a b) : 0≤t ∧ 0≤s ∧ 0≤a ∧ 0≤b := by
  obtain ⟨x,hx,rfl,rfl,rfl,rfl⟩:=p
  have := (S.sl_iff _).mp hx
  exact ⟨this _,this _,this _,this _⟩
end Pos

namespace Board
variable (M : S.Board v i j h k)
include M

theorem along_i {t₁ t₂ : ℤ} (h₁ : S.Pos i j h k t₁ s a b)
    (h₂ : S.Pos i j h k t₂ s a b) (ha : t₁ ≤ t) (hb : t ≤ t₂) : S.Pos i j h k t s a b :=
  (M.switch.along_j h₁.switch h₂.switch ha hb).switch

theorem along_h {a₁ a₂ : ℤ} (h₁ : S.Pos i j h k t s a₁ b)
    (h₂ : S.Pos i j h k t s a₂ b) (ha : a₁ ≤ a) (hb : a ≤ a₂) : S.Pos i j h k t s a b :=
  (M.diagonal.along_i h₁.diagonal h₂.diagonal ha hb).diagonal

theorem next_j : ∃ (w : V) (n : ℤ) (g : I), 1 ≤ n ∧ S.Board w i g h k ∧
    S.level j w=n ∧ S.level g v=n ∧ S.speed v (S.row g) j= -1 ∧
    w.val=v.val+n • S.step v j := by
  obtain ⟨w,n,g,hn,hw,hg,hg',he⟩ := S.climb_edge M.j0
  have hf (l) (hl : S.level l v=0) : l≠g := by rintro rfl;omega
  have ha := (S.level_zero _ _).mp M.j0
  refine ⟨w,n,g,hn,⟨S.base_edge M.i0 ha M.ij.symm hw,hg',
    S.base_edge M.h0 ha M.jh hw,S.base_edge M.k0 ha M.jk hw,
    hf _ M.i0,M.ih,M.ik,(hf _ M.h0).symm,(hf _ M.k0).symm,M.hk⟩,?_,hg,
    by rw [speed,he],hw⟩
  change S.sl j w.val = n
  rw [hw,S.sl_shift,S.coeff_unit M.j0, show S.sl j v.val=0 from M.j0];ring

end Board

end Oda.Concrete.Smooth

