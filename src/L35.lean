import L34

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

theorem cap_below {p:R4} (hi:S.val p i=t) (hj:S.val p j=s)
    (hh:a≤S.val p h) (hk:b≤S.val p k) (R:S.Pos i j h k t s a b)
    (l:I) (eh:S.normal l (embed (S.step v h))≤0) (ek:S.normal l (embed (S.step v k))≤0) :
    0≤S.val p l:=by
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=R
  have he:=M.objective (S.normal l) (p:=p) (x:=x)
    (by rw [bank_real,xi];exact hi) (by rw [bank_real,xj];exact hj)
  rw [bank_real,bank_real,xh,xk] at he
  have hf : S.normal l p ≤ S.normal l (embed x):=by
    apply sub_nonpos.mp
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) eh)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) ek)
  exact sub_nonneg.mpr (hf.trans ((S.exact_hull _).mp (one_site.mp hx) l))

theorem cap_hull {p:R4} (hi:S.val p i=t) (hj:S.val p j=s)
    (R:∀v:V,∀h k,S.Board v i j h k→∃a b,S.Pos i j h k t s a b ∧ a≤S.val p h ∧ b≤S.val p k):
    p∈hull V:=by
  refine (S.val_hull _).mpr ?_
  intro l
  obtain ⟨_,_,_,N,eh,ek⟩:=M.summit (S.normal l)
  obtain ⟨_,_,Q,hh,hk⟩:=R _ _ _ N
  exact N.cap_below hi hj hh hk Q l eh ek

theorem roofed {p:R4} (hi:S.val p i=t) (hj:S.val p j=s)
    (R:∀v:V,∀h k,S.Board v i j h k→S.Pos i j h k t s 0 0)
    (D:∀h,S.Arch i j h→0≤S.val p h): p∈hull V:=by
  apply M.cap_hull hi hj
  intro v h k N
  exact ⟨0,0,R _ _ _ N,by rw [Int.cast_zero];exact D _ N.arch,by rw [Int.cast_zero];exact D _ N.swap.arch⟩

end Board

end Oda.Concrete.Smooth

