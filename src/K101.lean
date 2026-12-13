import K100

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
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem left_y {p q:ℤ} (hz:S.Near z i j) (hr:1≤r) (hp:0<p) (hq:0<q)
    (A:S.Ask z i j h k p q m) (hpq:p≤q) : S.Offer z i j h k p q m := by
  obtain ⟨ha,hc⟩ := B.force_y hz hr hp hq A
  obtain ⟨hb,hd⟩ := B.swap.force_y hz hr hq hp A.swap
  have H (t s:ℤ) (P:S.Pos i j h k 2 1 t s) (he:p*t+q*s=m) : t+s≤2 := by
    have := (B.yl P).1
    rcases (show 0<a*t ∨ 0<b*s by omega) with ht|hs
    · obtain ⟨u,y,Q,hu,hy,hh⟩ := B.cover_y hr ha hb hc hd P ht
      have := A.charge hp hq he Q hu hy;omega
    obtain ⟨u,y,Q,hu,hy,hh⟩ := B.swap.cover_y hr hb ha hd hc P.swap hs
    have := A.charge hp hq he Q.swap hy hu;omega
  have U := B.unit_x ha hc
  have W := (B.swap.unit_x hb hd).swap
  rcases hpq.eq_or_lt with he|he
  · obtain ⟨t,s,_,_,P,_,_,_,hP,_⟩ := A.rim B.base hp hq
    exact A.equal_sum hp hz he P (H _ _ P hP) U W
  apply A.unequal B.base hp hq hz he H W
  intro Q
  have hv := (B.yl Q).1
  exact B.lift_x (by omega) (by omega) (by omega) (by omega) Q

theorem from_y (hz:S.Near z i j) (hr:1≤r) : S.NewRay z i j h k := by
  intro p q m hp hq A
  rcases le_total p q with h|h
  · exact B.left_y hz hr hp hq A h
  exact (B.swap.left_y hz hr hq hp A.swap h).swap

end Bend

end Oda.Concrete.Smooth

