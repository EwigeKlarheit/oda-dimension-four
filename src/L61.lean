import L60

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

def Receive (S:Smooth V I) (i j:I) (p:R4):= ∃x∈S.plank i j 0 0,p-embed x∈hull V
namespace Triangle
variable (T:S.Triangle v y₁ y₂ i k g h j 1 c d')
include T

theorem collapsed_case {p:R4} (R:S.Outside z i) (ht:S.Tall i) (H:S.InnerRim i j p)
    (hc:c≤0) : S.Receive i j p :=by
  have ha:=T.gain
  rcases (show c= -1∨ c=0 by omega) with h|h
  · exact T.point_covered H h
  exact T.segment_covered R ht H h

theorem cut_unit (hc:0<c) (U:S.Shelter v w i j h k l n a b e)
    (bad:¬ S.Pos i j h k 1 0 2 0) :
    n=1 ∧ a=0:=by
  have hh:=U.lower T.elbow
  have hz:=U.width
  have hu:=U.upper U.top.unit
  have h1 : n+a≤1:=by
    by_contra! h
    exact bad (T.frame.along_h T.frame.unit hu (by omega) (by linarith only [h]))
  have h2 : a≥0:=by
    by_contra! hn
    linarith only [hh,h1,mul_neg_of_neg_of_pos hn hc]
  omega

end Triangle

end Oda.Concrete.Smooth

