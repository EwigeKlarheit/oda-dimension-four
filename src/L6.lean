import L5

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

omit [Fintype I] in
theorem Feed.pair {x₁ y₁ x₂ y₂ : ℤ}
    (Q : S.Pos i j h k 0 t x₁ y₁) (T : S.Pos i j h k 0 t x₂ y₂)
    (hn : x₁≠x₂ ∨ y₁≠y₂)
    (he : a*x₁+b*y₁=a*x₂+b*y₂) (hd : a*x₁+b*y₁≤a*S.D z h+b*S.D z k-m) :
    S.Feed z i j h k t a b m := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := Q
  obtain ⟨y,hy,hi',hj',hh',hk'⟩ := T
  exact ⟨x,⟨hx,hi,hj⟩,y,⟨hy,hi',hj'⟩,fun h=>by subst y;omega,
    by rw [hh,hk,hh',hk'];exact he,by rw [hh,hk];exact hd⟩

namespace Board
variable (M : S.Board v i j h k)
include M

theorem low_axis {p : R4} (hp : S.Faced i j 0 t p) (hn : ∀ x : L4,p≠embed x)
    (hx : S.Pos i j h k 0 t 0 0) (he : (bank S h).r p=0) :
    S.edgeAt i j 0 t h 0 := by
  obtain ⟨x,hx,hi,hj,_,_⟩ := hx
  have hu:(S.plank i j 0 t).Nonempty := ⟨x,hx,hi,hj⟩
  have nonneg (y) (hy:y∈S.plank i j 0 t) : 0≤(bank S h).s y := by
    rw [bank_int]; exact (S.sl_iff _).mp hy.1 h
  obtain ⟨u,hu',h₁,w₁⟩ := M.rail_side hu hp nonneg he (S.normal k)
  obtain ⟨w,hw',h₂,w₂⟩ := M.rail_side hu hp nonneg he (-S.normal k)
  rw [bank_int] at h₁ h₂
  refine ⟨u,hu',w,hw',?_,h₁,h₂⟩
  rintro rfl
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff] at w₂
  obtain ⟨y,hy⟩:=M.chart_int hp (m:=0) (n:=S.sl k u) (by simpa using he)
    (by rw [← bank_at,bank_real,bank_real,le_antisymm w₁ w₂])
  exact hn y hy

end Board

end Oda.Concrete.Smooth

