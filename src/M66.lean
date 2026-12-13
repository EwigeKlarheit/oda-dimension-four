import M65

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Block
variable {c d:α} (D:Block X n t a b c d)
include D

theorem one:n (X a)=t:= (D.all a).mpr (.inl rfl)
theorem two:n (X b)=t:= (D.all b).mpr (.inr (.inl rfl))
theorem three:n (X c)=t:= (D.all c).mpr (.inr (.inr (.inl rfl)))
theorem four:n (X d)=t:= (D.all d).mpr (.inr (.inr (.inr rfl)))

theorem left:Block X n t b a c d:=by
  refine ⟨D.ab.symm,D.bc,D.bd,D.ac,D.ad,D.cd,?_⟩
  intro l;rw [D.all];tauto

theorem right:Block X n t c b a d:=by
  refine ⟨D.bc.symm,D.ac.symm,D.cd,D.ab.symm,D.bd,D.ad,?_⟩
  intro l;rw [D.all];tauto

theorem diag:Block X n t a c b d:=by
  refine ⟨D.ac,D.ab,D.ad,D.bc.symm,D.cd,D.bd,?_⟩
  intro l;rw [D.all];tauto

theorem opposite:Block X n t d b c a:=by
  refine ⟨D.bd.symm,D.cd.symm,D.ad.symm,D.bc,D.ab.symm,D.ac.symm,?_⟩
  intro l;rw [D.all];tauto

end Block

end Oda.Concrete.Smooth

