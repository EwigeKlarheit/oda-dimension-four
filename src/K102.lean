import K101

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

theorem fixed_pair (hz:S.Near z i j) (ha:1≤a) (hb:1≤b)
    (hc:1≤c) (hd:1≤d') : S.SumHit j i h k := by
  rcases B.rate.eq_or_lt with hr|hr
  · have U := B.reverse hr.symm
    exact SumHit.units (U.unit_x (by omega) ha) (U.swap.unit_x (by omega) hb).swap
  by_cases hu : r≤c
  · by_cases hv : r≤d'
    · exact SumHit.units (B.good_y hr ha hu).switch (B.swap.good_y hr hb hv).swap.switch
    obtain ⟨hb',hd'⟩ := B.swap.deficient hr hb (by omega)
    exact ⟨0,2,1,1,(B.swap.bad_y (by omega) hb' hd').swap.switch,
      (B.lift_xy hz (by omega) (by omega) (by omega) (by omega)).switch,
      by omega,by omega,by omega⟩
  obtain ⟨ha',hc'⟩ := B.deficient hr ha (by omega)
  have hh := (B.bad_y (by omega) ha' hc').switch
  by_cases hv : r≤d'
  · exact ⟨2,0,1,1,hh,(B.lift_xy hz (by omega) (by omega) (by omega) (by omega)).switch,
      by omega,by omega,by omega⟩
  obtain ⟨hb',hd'⟩ := B.swap.deficient hr hb (by omega)
  exact ⟨2,0,0,2,hh,(B.swap.bad_y (by omega) hb' hd').swap.switch,by omega,by omega,by omega⟩

theorem fixed_one (hz:S.Near z i j) (ha:1≤a) (hb:0≤b) (hc:1≤c) (hd:1≤d')
    (H:b=0 → r≤c → S.SumHit j i h k) : S.SumHit j i h k := by
  rcases hb.eq_or_lt with he|he
  · by_cases hr : r≤c
    · exact H he.symm hr
    obtain ⟨ha',hc'⟩ := B.deficient (by omega) ha (by omega)
    exact ⟨2,0,1,1,(B.bad_y (by omega) ha' hc').switch,
      (B.mixed_y ha' hc' he.symm hd).switch,by omega,by omega,by omega⟩
  exact B.fixed_pair hz ha he hc hd

end Bend

end Oda.Concrete.Smooth

