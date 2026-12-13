import K46

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Track (S : Smooth V I) (i j : I) (t r : ℤ) (P : Pad) : Prop where
  chart : ∃ (v:V) (h k:I), S.Board v i j h k
  nonempty : (S.plank i j t r).Nonempty
  axis : P.axis=Board.axis S i j
  vi : S.sl i P.a=t
  vj : S.sl j P.a=r

namespace Track
variable {P : Pad} (N : S.Track i j t r P)
include N

omit [Fintype I] in
theorem site : P.site x ↔ S.sl i x=t ∧ S.sl j x=r := by
  rw [Board.axis_site N.axis,N.vi,N.vj]

omit [Fintype I] in
theorem plane {p : R4} : P.on p ↔ (bank S i).r p=t ∧ (bank S j).r p=r := by
  rw [Board.axis_on N.axis,N.vi,N.vj]

theorem body {p : R4} : P.body (S.rail i j t r) p ↔ S.Faced i j t r p := by
  rw [Pad.body,N.plane];exact and_assoc

theorem holds : P.holds (S.rail i j t r) x ↔ x ∈ S.plank i j t r := by
  obtain ⟨_,_,_,M⟩ := N.chart
  refine ⟨fun hx => M.rail_actual N.nonempty (N.body.mp (P.real_of_int _ hx)),fun hx => ?_⟩
  exact ⟨N.site.mpr hx.2,rail_bound hx⟩

theorem integral : P.Integral (S.rail i j t r) := by
  obtain ⟨_,_,_,M⟩ := N.chart
  constructor
  · intro p hp X
    obtain ⟨x,hx,h⟩ := M.rail_top (N.body.mp hp) N.nonempty (extend X.n)
    exact ⟨x,N.holds.mpr hx,by rw [← X.at_int];exact add_le_add_right h _⟩
  intro p hp a ha X
  obtain ⟨x,hx,he,h⟩ := M.rail_side N.nonempty (N.body.mp hp)
    (fun _ h => (N.holds.mpr h).2 a) ha (extend X.n)
  exact ⟨x,N.holds.mpr hx,he,by rw [← X.at_int];exact add_le_add_right h _⟩

end Track

end Oda.Concrete.Smooth

