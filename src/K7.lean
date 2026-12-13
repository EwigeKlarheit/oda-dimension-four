import K6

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
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 d')
include T

theorem axis_low (he : S.climb h (fun r => r=g ∨ r=k)) :
    ∃ t s : ℤ, S.Pos i j h k t s 2 0 ∧ t≤1 ∧ t+s=3 := by
  obtain ⟨x,hx,hh,h₀,h₁⟩ := second_sample T.north.h0 he
  have hk := h₁ _ T.north.hk.symm T.north.k0 (.inr rfl)
  have hg := h₁ _ T.north.jh T.north.j0 (.inl rfl)
  rw [T.plane,hk,hh,mul_zero] at hg
  exact ⟨_,_,⟨x,hx,rfl,rfl,hh,hk⟩,(h₀ _ T.north.i0 T.north.ih).1,by omega⟩

theorem axis_two (he : S.climb h (fun r => r=g ∨ r=k)) (ht : 1≤t)
    (hs : 1≤s) (heq : t+s=3) : S.Pos i j h k t s 2 0 := by
  obtain ⟨t₁,s₁,A,ha,hb⟩ := T.axis_low he
  obtain ⟨s₂,t₂,B,hc,hd⟩ := T.switch.axis_low he
  apply T.base.mix (n:=t₂-t₁) (m:=t-t₁) A B.switch (by omega) (by omega) (by omega)
  · ring
  · rw [show s₁=3-t₁ by omega,show s₂=3-t₂ by omega,show s=3-t by omega];ring
  · ring
  · ring

end Triangle

end Oda.Concrete.Smooth

