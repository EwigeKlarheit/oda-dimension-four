import M24

set_option autoImplicit false
namespace Oda.Concrete.White
variable {d m n : ℤ} {A B C : ℤ → ℤ}

structure Wheel (d:ℤ) (A:ℤ→ℤ) : Prop where
  pos : 1<d
  eq : ∀m,A m=(A 1*m)%d
  unit : ∀m,A m=0 → m%d=0

namespace Wheel
variable (a:Wheel d A)
include a

theorem lo (m:ℤ) : 0≤A m := by
  rw [a.eq m]; exact Int.emod_nonneg _ (by have := a.pos;omega)

theorem hi (m:ℤ) : A m<d := by
  rw [a.eq m]; exact Int.emod_lt_of_pos _ (by have := a.pos;omega)

theorem same : A m=A n ↔ m%d=n%d := by
  constructor
  · intro e
    have := a.unit (m-n) (by rw[a.eq,mul_sub, Int.sub_emod, ←a.eq m, ←a.eq n,e,sub_self]; simp)
    exact (Int.modEq_iff_dvd.mpr (Int.dvd_of_emod_eq_zero this)).symm
  · intro e; rw[a.eq m, a.eq n,Int.mul_emod,Int.mul_emod _ n,e]

theorem add (m n:ℤ) : A (m+n) = A m+A n ∨ A (m+n)=A m+A n-d := by
  have hh : A (m+n)=(A m+A n)%d := by
    rw [a.eq (m+n),mul_add,Int.add_emod,←a.eq m,←a.eq n]
  have := a.lo m; have := a.hi m
  have := a.lo n; have := a.hi n
  by_cases h:A m+A n<d
  · left; rw[hh,Int.emod_eq_of_lt (by omega) h]
  · right
    have h' : (A m+A n-d)%d=A m+A n-d:=Int.emod_eq_of_lt (by omega) (by omega)
    rwa [hh,←Int.sub_emod_right (A m + A n) d]

end Wheel

end Oda.Concrete.White

