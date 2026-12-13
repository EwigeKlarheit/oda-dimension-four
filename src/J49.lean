import J48

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


def duo (j l : I) : Finset I := by
  classical
  exact {j,l}

structure Twin (S : Smooth V I) (z : L4) (i j l : I) (b : ℤ) : Prop where
  lab : S.Label z i b (duo j l)
  jl : j ≠ l
  hd : ∀ a, 3 ≤ S.D z a

namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

omit [Fintype I] in
theorem add (x : L4) : S.sl j x + S.sl l x = 1+b*S.sl i x := by
  classical
  simpa [duo,T.jl] using T.lab.sum x

omit [Fintype I] in
theorem total : S.D z j + S.D z l = 2+b*S.D z i := by
  classical
  simpa [duo,T.jl] using T.lab.total

omit [Fintype I] in
theorem ij : i ≠ j := fun h => T.lab.omitRow (by simp [duo,h])

omit [Fintype I] in
theorem il : i ≠ l := fun h => T.lab.omitRow (by simp [duo,h])

omit [Fintype I] in
theorem flip : S.Twin z i l j b := by
  classical
  have he : duo l j = duo j l := by ext; simp [duo,or_comm]
  exact ⟨he.symm ▸ T.lab,T.jl.symm,T.hd⟩

omit [Fintype I] in
theorem rem (hi : S.level i v = 0) (hj : S.level j v = 0) : S.level l v = 1 := by
  have ha := T.add v
  change S.sl i v = _ at hi;change S.sl j v = _ at hj;change S.sl l v = _
  rw [hi,hj,mul_zero] at ha;omega

theorem start : ∃ v : V, S.level i v = 0 ∧ S.level j v = 0 := by
  obtain ⟨v,hv,ha⟩ := T.lab.label_present (j:=l) (by simp [duo])
  have he := T.add v
  change S.sl i v = _ at hv;change S.sl l v = _ at ha
  rw [hv,ha,mul_zero] at he
  refine ⟨v,hv,?_⟩;change S.sl j v = _;omega

end Twin

end Oda.Concrete.Smooth

