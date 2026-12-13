import Q6

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Tangent
open OdaXII
variable {V : Finset L4}
variable (C : Atlas V)

namespace Atlas

def index (v : V) (i : C.walls) : Fin 4 :=
  if h : i.val.1 v.val = i.val.2 then Classical.choose (C.active v i h) else 0

theorem chosen (v : V) (i : C.walls) (hi : i.val.1 v.val = i.val.2) :
    i = C.wall v (C.index v i) := by
  rw [index, dif_pos hi]
  exact Classical.choose_spec (C.active v i hi)

theorem paired (v : V) (i : C.walls) (hi : i.val.1 v.val = i.val.2) (j : Fin 4) :
    i.val.1 (C.b v j) = - (if j = C.index v i then 1 else 0) := by
  conv_lhs => rw [C.chosen v i hi]
  exact congrArg Neg.neg (C.unit_pair v _ _)

def presentation : Smooth V C.walls where
  nonempty := C.nonempty
  row i := i.val.1
  height i := i.val.2
  exact_hull := C.membership
  touches := by
    rintro ⟨_, ⟨⟨v, j⟩, rfl⟩⟩
    exact ⟨v, rfl⟩
  edge v i := C.b v (C.index v i)
  dual := by
    intro v i hi
    exact (C.paired v i hi (C.index v i)).trans (by simp)
  off := by
    intro v i j hi hj hne
    have hkj : C.index v j ≠ C.index v i := by
      intro e
      exact hne ((C.chosen v i hi).trans ((congrArg (C.wall v) e.symm).trans (C.chosen v j hj).symm))
    exact (C.paired v i hi (C.index v j)).trans (by rw [if_neg hkj, neg_zero])
  separates := by
    intro v x hx
    have hz (k : Fin 4) : extend (C.q v k) x = 0 := by
      have h := hx (C.wall v k) rfl
      change extend (-C.q v k) x = 0 at h
      simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using h
    conv_lhs => rw [← C.expansionR v x]
    simp [hz]

theorem idp (C : Atlas V) : IDP V := by
  letI : Fintype C.walls := C.finite.fintype
  exact C.presentation.integer_decomposition

end Atlas

end Oda.Concrete.Tangent

