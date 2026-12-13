import L80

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

variable {u:V}

namespace Peak
variable (P:S.Peak v w u i j h k l n b)
include P

omit [Fintype I] in
theorem lift (Q:S.Pos i j l k t s 0 f) :
    S.Pos i j h k t s (n+(1-n)*t+b*s-f) f:=by
  obtain ⟨x,hx,rfl,rfl,xl,rfl⟩:=Q
  exact ⟨x,hx,rfl,rfl,by linarith only [P.slack x,xl],rfl⟩

omit [Fintype I] in
theorem front (Q:S.Pos i j h k t s a e):
    S.Pos i j l k t s (n+(1-n)*t+b*s-a-e) e:=by
  obtain ⟨x,hx,rfl,rfl,rfl,rfl⟩:=Q
  exact ⟨x,hx,rfl,rfl,by linarith only [P.slack x],rfl⟩

omit [Fintype I] in
theorem gate (A:S.Pos i j l k 1 1 0 0) : S.Pos i j h k 1 1 (1+b) 0 :=by
  convert P.lift A using 1;ring

theorem floor_site {a e:ℤ} (ha:0≤a) (he:0≤e) (h₀:a+e≤n):
    S.Pos i j h k 0 0 a e:=by
  have h₁:S.Pos i j h k 0 0 n 0:=by simpa using P.lift P.left.at_corner
  have h₂:S.Pos i j k h 0 0 n 0:=by simpa using P.swap.lift P.right.at_corner
  have hn:=P.width
  exact P.base.along_h (P.base.swap.along_h P.base.swap.at_corner h₂ he (by omega)).swap
    (P.base.mix (n:=n) (m:=e) (a:=n-e) (b:=e) h₁ h₂.swap (by omega) he (by omega)
      (by ring) (by ring) (by ring) (by ring)) ha (by omega)

theorem rise (A:S.Triangle v y₁ y₂ i j g h k 1 c d') (hc:0<c):
    n=1 ∧ S.Pos i j h k 1 1 (1+b) 0 ∧ S.Pos i j h k 1 1 1 0 :=by
  obtain ⟨x,hx,xi,xk,xh,xj⟩:=A.elbow
  have eq:=P.slack x
  rw [xi,xj,xh,xk,mul_zero] at eq
  have hn:=P.width
  have h₀:n=1:=by
    by_contra H
    linarith only [eq,(S.sl_iff _).mp hx l,mul_neg_of_neg_of_pos (show 1-n<0 by omega) hc]
  have Q:S.Pos i j l k (1+c) 0 0 0:=⟨_,hx,xi,xj,by rw [h₀] at eq;linarith only [eq],xk⟩
  exact ⟨h₀,P.gate (P.left.vertical_pair Q (by omega)).2,
    A.one_cost (by omega) (by omega) (by omega)⟩

end Peak

end Oda.Concrete.Smooth

