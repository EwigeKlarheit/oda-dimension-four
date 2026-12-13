import K173

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r a b c d')
include B
theorem neg_left (hz:S.Near z i j) (F:S.Final i j) (A:S.Tight z i j h m x)
    (hh:1≤S.sl h x) (ha:a<0) : S.Stroll i j h k x := by
  obtain ⟨ea,hb,_⟩:=B.negative hz ha
  subst a
  rcases B.negative_x hz ha with ⟨_,U⟩|⟨hd,hc,_,U⟩|⟨hr,hc,hd,_,_⟩
  · have := A.lower U;omega
  · obtain ⟨hx,hy⟩:=A.fixed U hh
    by_cases eb:b=1
    · subst b
      exact False.elim (B.swap.no_triple F (hd.trans B.rate))
    apply A.step (B.strip_x (m:=2) rfl (by decide) (by omega) (by omega)) (by omega)
    intro p q P hp
    have hu := (B.lower P).1
    have := P.nn.2.2.2
    have hq:1≤q := by
      by_contra! e
      have eq:q=0 := by omega
      rw [eq,mul_zero] at hu;omega
    rw [hy,sub_self,mul_zero];omega
  subst c;subst d'
  exact False.elim ((B.reverse hr).no_triple F.swap (by decide))
end Bend

end Oda.Concrete.Smooth

