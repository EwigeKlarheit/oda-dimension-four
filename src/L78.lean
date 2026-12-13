import L77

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

namespace Blank
variable (X:S.Blank v i j h k)
include X

theorem cap_hit {p:R4} (R:S.Outside z i) (ht:S.Tall i)
    (H:S.InnerRim i j p) (hn:¬S.Receive i j p)
    (U:S.Shelter v w i j h k l n a b e) (hu:n+a=1) :
    S.Pos i j l k 1 0 0 1:=by
  by_contra fail
  obtain ⟨_,c,d',_,_,T⟩:=U.top.contract_k fail
  have hc:0<c:=lt_of_not_ge (fun hd=>hn (T.collapsed_case R ht H hd))
  have h₁:e=0:=by
    obtain ⟨x,hx,xi,xj,xl,xk⟩:=T.end_bar hc.le
    have hx':S.sl k x≠0:=by omega
    have xh:=(X.axes ⟨x,hx,xi,xj,rfl,rfl⟩).resolve_right hx'
    have eq:=U.eq x
    rw [xi,xj,xh,xk,xl,mul_zero,mul_one] at eq
    exact (mul_eq_zero.mp (show e*c=0 by omega)).resolve_right hc.ne'
  subst e
  have hy:¬S.Pos i j l k 1 0 2 1:=by
    rintro ⟨x,hx,xi,xj,xl,xk⟩
    have eq:=U.eq x
    rw [xi,xj,xl,mul_zero,mul_one,zero_mul] at eq
    have :=(S.sl_iff _).mp hx h
    omega
  exact hn (T.cut_covered H hc (T.wide_end hc hy) hy)

theorem slope {p:R4} (R:S.Outside z i) (ht:S.Tall i)
    (H:S.InnerRim i j p) (hn:¬S.Receive i j p)
    (U:S.Shelter v w i j h k l n a b e) (hu:n+a=1) : e= -1:=by
  have h₁:=X.axes (U.upper (X.cap_hit R ht H hn U hu))
  simp only [mul_one,mul_zero] at h₁
  omega

end Blank

end Oda.Concrete.Smooth

