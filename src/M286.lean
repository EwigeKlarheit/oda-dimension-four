import M285

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

/-- All actual first-layer holes are excluded. -/
theorem Outside.impossible (R:S.Outside z i):False:=by
  obtain ⟨B,N,T,X,A⟩:=R.eight
  exact A.impossible R

theorem split_one (S:Smooth V I) (i:I) (z:L4)
    (h:∀j,0≤S.D z j) (e:S.D z i=1) : Split V z:=by
  by_contra hn
  exact Outside.impossible (S:=S) (i:=i) (z:=z) ⟨h,e,hn⟩

theorem first_slice (S:Smooth V I) (i:I):(S.facet i).chart.mixed:=
  (chart_mixed _).mpr fun z hz h=>S.split_one i z (S.nonnegative z hz) ((S.depth_one i z).mp h)

theorem two_normal (S:Smooth V I):TwoNormal V:=by
  intro z hz
  by_cases hc:∃i,S.D z i=1
  · obtain ⟨i,hi⟩:=hc; exact S.split_one i z (S.nonnegative z hz) hi
  exact split_unless_one (S:=S) hz (not_exists.mp hc)

/-- Four-dimensional integer decomposition for every smooth lattice presentation. -/
theorem integer_decomposition (S:Smooth V I):IDP V:=OdaXII.idp_of_twoNormal V S.two_normal

end Oda.Concrete.Smooth

