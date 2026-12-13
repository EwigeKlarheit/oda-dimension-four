import L35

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

namespace Board
variable (M : S.Board v i j h k)
include M

theorem rectangle {p:R4} (hi:S.val p i=t) (hj:S.val p j=s)
    (hh:a≤S.val p h) (hh':S.val p h≤b) (hk:c≤S.val p k) (hk':S.val p k≤e)
    (R:∀m n,m=a∨m=b→n=c∨n=e→S.Pos i j h k t s m n):
    p∈hull V:=by
  refine (S.val_hull _).mpr ?_
  intro l
  have pick (x:ℝ) (a b:ℤ) (f:ℝ) (h₁:a≤x) (h₂:x≤b) : ∃m:ℤ,(m=a∨m=b) ∧ (x-m)*f≤0 :=by
    rcases le_total f 0 with h|h
    · exact ⟨a,.inl rfl,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) h⟩
    exact ⟨b,.inr rfl,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) h⟩
  obtain ⟨m,hm,m'⟩:=pick _ _ _ (S.normal l (embed (S.step v h))) hh hh'
  obtain ⟨n,hn,n'⟩:=pick _ _ _ (S.normal l (embed (S.step v k))) hk hk'
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=R m n hm hn
  have he:=M.objective (S.normal l) (p:=p) (x:=x)
    (by rw [bank_real,xi];exact hi) (by rw [bank_real,xj];exact hj)
  rw [bank_real,bank_real,xh,xk] at he
  have hf : S.normal l p ≤ S.normal l (embed x) :=
    sub_nonpos.mp (he.symm ▸ add_nonpos m' n')
  exact sub_nonneg.mpr (hf.trans ((S.exact_hull _).mp (one_site.mp hx) l))

end Board

end Oda.Concrete.Smooth

