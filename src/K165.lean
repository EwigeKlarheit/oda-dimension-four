import K164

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
theorem p_second (hn:n≤2) (hc:3≤n+c) (hr:S.climb h (fun f=>f=k)) :
    S.Pos i j h k 1 2 2 0 := by
  obtain ⟨x,hi,hj,hh,hk⟩:=T.base.site 1 2 2 0
  obtain ⟨y,hy,h₁,h₂⟩:=hr
  have hT:0<S.sl g x := by
    rw [T.plane,hi,hj,hh,hk,mul_zero]
    omega
  refine ⟨x,T.base.roll.high_strict hh hk ?_ hy h₁ (h₂ _ rfl),hi,hj,hh,hk⟩
  intro f hf
  rcases T.brim hf with e|e|e <;> subst f <;> omega

theorem p_lid (hc:3≤n+c) (hr:¬S.climb h (fun f=>f=k)) :
    ∃ l e, S.Lid h k l e := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩:=T.one_cost (t:=1) (s:=2) (by decide) (by decide) (by omega)
  obtain ⟨u,l,e,_,W⟩:=T.base.roll.cap hr hx hh hk (by omega) hx hh hk (by omega)
  exact ⟨l,e,W⟩
end Triangle

end Oda.Concrete.Smooth

