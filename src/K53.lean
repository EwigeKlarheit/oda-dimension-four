import K52

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

omit [Fintype I] in
theorem pos_of_plank (h k : I) (hx : x∈S.plank i j t s) :
    S.Pos i j h k t s (S.sl h x) (S.sl k x) :=
  ⟨x,hx.1,hx.2.1,hx.2.2,rfl,rfl⟩

omit [Fintype I] in
theorem Offer.make {x₁ y₁ x₂ y₂ : ℤ}
    (Q : S.Pos i j h k 1 2 x₁ y₁) (T : S.Pos i j h k 1 2 x₂ y₂)
    (hn : x₁≠x₂ ∨ y₁≠y₂)
    (he : a*x₁+b*y₁=a*x₂+b*y₂) (hd : a*x₁+b*y₁≤a*S.D z h+b*S.D z k-m) :
    S.Offer z i j h k a b m := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := Q
  obtain ⟨y,hy,hi',hj',hh',hk'⟩ := T
  exact ⟨x,⟨hx,hi,hj⟩,y,⟨hy,hi',hj'⟩,fun h=>by subst y;omega,
    by rw [hh,hk,hh',hk'];exact he,by rw [hh,hk];exact hd⟩

namespace Ask
variable (A : S.Ask z i j h k a b m)
include A

theorem low (U : S.Pos i j h k 2 1 t s) : m ≤ a*t+b*s := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := U
  rw [← hh,← hk];exact A.min x ⟨hx,hi,hj⟩

theorem under (M : S.Board v i j h k) (hz : S.Near z i j)
    (ha : 0≤a) (hb : 0≤b) (hc : 0<a+b) :
    ∃ t s, S.Pos i j h k 1 2 t s ∧ a*t+b*s<a*S.D z h+b*S.D z k-m := by
  obtain ⟨t,s,u,w,Q,T,hh⟩ := M.clearance hz (a:ℝ) (b:ℝ) (by exact_mod_cast ha)
    (by exact_mod_cast hb)
  have he : 2*(a*(t+u)+b*(s+w))+(a+b)≤2*(a*S.D z h+b*S.D z k) := by exact_mod_cast hh
  exact ⟨t,s,Q,by linarith only [he,A.low T,hc]⟩

theorem rim (M : S.Board v i j h k) (ha : 0<a) (hb : 0<b) :
    ∃ p q r u : ℤ, S.Pos i j h k 2 1 p q ∧ S.Pos i j h k 2 1 r u ∧
      p<r ∧ u<q ∧ a*p+b*q=m ∧ a*r+b*u=m := by
  obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := A.edge
  have hu := pos_of_plank h k hx
  have hv := pos_of_plank h k hy
  rcases lt_trichotomy (S.sl h x) (S.sl h y) with he|he|he
  · exact ⟨_,_,_,_,hu,hv,he,lt_of_mul_lt_mul_left (by linarith only [h₁,h₂,mul_lt_mul_of_pos_left he ha]) hb.le,h₁,h₂⟩
  · have hf : S.sl k x=S.sl k y := mul_left_cancel₀ hb.ne'
      (by rw [he] at h₁;linarith only [h₁,h₂] : b*S.sl k x=b*S.sl k y)
    exact False.elim (hn (M.eq (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm) he hf))
  exact ⟨_,_,_,_,hv,hu,he,lt_of_mul_lt_mul_left (by linarith only [h₁,h₂,mul_lt_mul_of_pos_left he ha]) hb.le,h₂,h₁⟩

end Ask

end Oda.Concrete.Smooth

