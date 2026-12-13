import P109

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable (M : Rope (S.deck i t) H P Q w y) (T : S.Triad i H e r s P Q)
include M T

omit M T in
theorem scale {n : ℤ} (x : L4) (h : Lower Q P H x) (hn : 0≤n) :
    n*Q x≤0 ∧ (n*Q x=0 → n*P x≤0) ∧ (n*Q x=0 → n*P x=0 → n≤n*H x) := by
  rcases hn.eq_or_lt with e|e
  · simp only [←e,zero_mul,le_refl,implies_true,and_self]
  have zero {k : ℤ} (a : n*k=0) : k=0 := (mul_eq_zero.mp a).resolve_left e.ne'
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hn h.1,
    fun a=>mul_nonpos_of_nonneg_of_nonpos hn (h.2.1 (zero a)),
    fun a b=>le_mul_of_one_le_right hn (h.2.2 (zero a) (zero b))⟩

structure End (S : Smooth V I) (i j h k : I) (v : V) (w y : L4) : Prop where
  board : S.Board v i j h k
  zero : S.sl j w=0 ∧ S.sl h w=0 ∧ S.sl k w=0
  one : S.sl j y=0 ∧ S.sl h y=0 ∧ S.sl k y=1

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

end Edge35

end Oda.Concrete.Smooth
