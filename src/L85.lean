import L84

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

theorem rise_nn (A:S.Triangle v y₁ y₂ i j g h k 1 c d') : 0≤c:=by
  have Q:S.Pos i j h k 1 0 1 0:=by convert P.lift P.left.unit using 1;ring
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=Q
  have he:=(S.sl_iff _).mp hx g
  rw [A.plane,xi,xj,xh,xk,mul_one,mul_zero] at he
  omega

theorem bent {p:R4} (R:S.Outside z i) (ht:S.Tall i) (H:S.InnerRim i j p)
    (bad:¬S.Pos i j h k 1 1 0 0):S.Receive i j p:=by
  obtain ⟨g,c,d',_,_,A⟩:=P.base.triangle_of_missing bad
  have hc:=P.rise_nn A
  have hd:=P.swap.rise_nn A.swap
  rcases hc.eq_or_lt with u|u
  · rcases hd.eq_or_lt with t|t
    · obtain ⟨x,hx,xi,xj⟩:=R.high_flank ht P.base.flank
      have eq:=(S.sl_iff _).mp hx g
      rw [A.plane,xi,←u,←t,zero_mul,zero_mul] at eq;omega
    exact P.swap.tilt H A.swap t u.symm
  rcases hd.eq_or_lt with t|t
  · exact P.tilt H A u t.symm
  exact P.double H A u t

theorem covered {p:R4} (R:S.Outside z i) (ht:S.Tall i) (H:S.InnerRim i j p):
    S.Receive i j p:=by
  by_cases a:S.Pos i j h k 1 1 0 0
  · by_cases e:S.Pos i j l k 1 1 0 0
    · by_cases f:S.Pos i j l h 1 1 0 0
      · exact P.open_floor R ht H a e f
      exact P.swap.turn.bent R ht H f
    exact P.turn.bent R ht H e
  exact P.bent R ht H a

end Peak

end Oda.Concrete.Smooth

