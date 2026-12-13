import P155

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge36
open Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable (M : Rope (S.deck i t) H P Q w y) (T : S.Triad i H e r s P Q)
include M T

theorem edge_chart (ht : t=0 ∨ t=1) :
    ∃ v:V, ∃ j h k, End S i j h k v w y := by
  obtain ⟨v,j,h,k,B,xj,xh,xk,lj,lh,lk⟩ := base_chart M T ht
  have nn := (S.sl_iff _).mp M.tip.1
  obtain ⟨qj,pj,hj⟩ := scale _ lj (nn j)
  obtain ⟨qh,ph,hh⟩ := scale _ lh (nn h)
  obtain ⟨qk,pk,hk⟩ := scale _ lk (nn k)
  have g (R : L4 →+ ℤ) : R y-R w=S.sl j y*R (S.step v j)+
      S.sl h y*R (S.step v h)+S.sl k y*R (S.step v k) := by
    have u := B.loss R w
    have t := B.loss R y
    rw [xj,xh,xk,M.base.2] at u
    rw [M.tip.2] at t
    unfold speed at u t
    linear_combination u-t
  have l := g Q
  have m := g P
  have n := g H
  rw [M.q] at l
  rw [M.p] at m
  rw [M.h] at n
  have j₁ := nn j;have h₁ := nn h;have k₁ := nn k
  have jl : S.sl j y+S.sl h y+S.sl k y≤1 := by omega
  have lb : 1≤S.sl j y+S.sl h y+S.sl k y := by
    by_contra! bad
    rw [show S.sl j y=0 by omega,show S.sl h y=0 by omega,show S.sl k y=0 by omega,
      zero_mul,zero_mul,zero_mul] at n;omega
  rcases eq_or_lt_of_le j₁ with j₂|j₂
  · rcases eq_or_lt_of_le h₁ with h₂|h₂
    · exact ⟨_,_,_,_,B,⟨xj,xh,xk⟩,by omega⟩
    exact ⟨_,_,_,_,B.swap,⟨xj,xk,xh⟩,by omega⟩
  exact ⟨_,_,_,_,B.rotate,⟨xh,xk,xj⟩,by omega⟩


end Edge36

end Oda.Concrete.Smooth
