import K128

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
variable (T:S.Triangle v y₁ y₂ i j g h k n c d')
include T
theorem second_q (hd:2≤d') (hn:1≤n) (P:S.Pos i j h k 2 1 0 b) (hb:2≤b) :
    S.Pos i j h k 1 2 0 2 := by
  obtain ⟨x,hi,hj,hh,hk⟩ := T.base.site 1 2 0 2
  obtain ⟨y,hy,_,_,hyh,hyk⟩ := P
  have hg : 0<S.sl g x := by rw [T.plane,hi,hj,hh,hk,mul_zero];omega
  refine ⟨x,T.base.swap.roll.high_strict hk hh ?_ hy (by omega) hyh,hi,hj,hh,hk⟩
  intro l he
  rcases T.brim he.swap with rfl|rfl|rfl <;> omega

theorem four_blocked (F:S.Final i j) (hn:n=1) (hc:c= -1) (hd:d'=1) : False := by
  classical
  subst n;subst c;subst d'
  let U : Finset I := {i,j,g,h}
  have h₁ := T.base;have h₂ := T.north;have h₃ := T.east
  have L:S.Collar k U := by
    constructor
    · simp only [U,Finset.mem_insert,Finset.mem_singleton]
      exact fun e=>by rcases e with e|e|e|e; exact h₁.ik e.symm;exact h₁.jk e.symm
                      exact h₂.jk e.symm;exact h₁.hk e.symm
    intro x
    simp [U,h₁.ij,h₁.ih,h₁.jh,h₂.ij,h₃.ij.symm,h₂.jh,T.plane]
    ring
  exact F.no_four h₁.jk L (by simp [U]) (by simp [U,h₁.ij,h₁.ih,h₁.jh,h₂.ij,h₃.ij.symm,h₂.jh])
end Triangle

end Oda.Concrete.Smooth

