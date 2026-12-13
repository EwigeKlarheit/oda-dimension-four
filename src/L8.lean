import L7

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

def Budget (S : Smooth V I) (z : L4) (i j h k : I) (s : ℤ) :=
  ∃ e f, S.Pos i j h k 1 s e f ∧ e≤S.D z h ∧ f≤S.D z k

def Oblique (S : Smooth V I) (z : L4) (i j h k : I) (t s : ℤ) :=
  ∀ a b m : ℤ, 0<a → 0<b → S.Bid z i j h k t s a b m → S.Feed z i j h k t a b m

theorem Oblique.swap (O:S.Oblique z i j h k t s) : S.Oblique z i j k h t s :=
  fun _ _ _ ha hb A => (O _ _ _ hb ha A.swap).swap

namespace Board
variable (M:S.Board v i j h k)
include M

theorem cheap (Q:S.Pos i j h k 1 s e f)
    (hh : ∀ x∈S.plank i j 1 s,e ≤ S.sl h x)
    (hk : ∀ x∈S.plank i j 1 s,f ≤ S.sl k x) : S.Oblique z i j h k t s := by
  intro a b m ha hb A
  exact False.elim ((A.lower_bound ha hb M hh hk).not_ge (A.sample Q))

theorem plain (Q:S.Pos i j h k 1 s 0 0) : S.Oblique z i j h k t s :=
  M.cheap Q (fun _ hx=>(S.sl_iff _).mp hx.1 h) (fun _ hx=>(S.sl_iff _).mp hx.1 k)

theorem unbalanced (Q:S.Pos i j h k 1 s 1 0)
    (A:S.Bid z i j h k t s a b m) (ha:0<a) (he:a<b) : False := by
  have hb:0<b:=by omega
  have h₁:=A.sample Q
  simp only [mul_one,mul_zero,add_zero] at h₁
  obtain ⟨x,hx,y,hy,hne,xe,ye⟩:=A.edge
  have gt (x:L4) (hx:x∈S.plank i j 1 s) (xe:a*S.sl h x+b*S.sl k x=m)
      : S.sl k x=0 := by
    have hx₀:=(S.sl_iff x).mp hx.1
    by_contra hn
    have hx':=le_mul_of_one_le_right hb.le (show 1≤S.sl k x by have := hx₀ k;omega)
    linarith only [xe,h₁,hx',he,mul_nonneg ha.le (hx₀ h)]
  have hu:=gt _ hx xe
  have hv:=gt _ hy ye
  rw [hu] at xe;rw [hv] at ye
  exact hne (M.eq (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)
    (mul_left_cancel₀ ha.ne' (by linarith only [xe,ye] : a*S.sl h x=a*S.sl h y)) (hu.trans hv.symm))

theorem diamond (P:S.Pos i j h k 0 t 1 0) (R:S.Pos i j h k 0 t 0 1)
    (Q:S.Pos i j h k 1 s 1 0) (T:S.Pos i j h k 1 s 0 1)
    (hh:1≤S.D z h) (hk:1≤S.D z k) : S.Oblique z i j h k t s := by
  intro a b m ha hb A
  have h₂:=A.sample T
  have h₀ : a=b := le_antisymm (le_of_not_gt (M.swap.unbalanced T.swap A.swap hb))
    (le_of_not_gt (M.unbalanced Q A ha))
  simp only [mul_one,mul_zero,zero_add] at h₂
  exact Feed.pair P R (.inl (by omega)) (by omega)
    (by linarith only [le_mul_of_one_le_right ha.le hh, le_mul_of_one_le_right hb.le hk,h₂])

end Board

end Oda.Concrete.Smooth

