import J62

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
def mirror (z : L4) (R : Row) : Row := ⟨-R.n,R.c + R.n z⟩

theorem mirror_s (z : L4) (R : Row) (x : L4) :
    (mirror z R).s x = R.s (z-x) := by
  simp [Row.s,mirror];ring

theorem mirror_r (z : L4) (R : Row) (p : R4) :
    (mirror z R).r p = R.r (embed z-p) := by
  simp [Row.r,mirror,extend_at];ring

structure Slice (S : Smooth V I) (i j : I) (t r : ℤ) (P : Pad) : Prop where
  terrace : S.Terrace i j t r
  axis : P.axis=Board.axis S i j
  vi : S.sl i P.a=t
  vj : S.sl j P.a=r

namespace Slice
variable {P : Pad} (N : S.Slice i j t r P)
include N

omit [Fintype I] in
theorem site : P.site x ↔ S.sl i x=t ∧ S.sl j x=r := by
  rw [Board.axis_site N.axis,N.vi,N.vj]

omit [Fintype I] in
theorem plane {p : R4} : P.on p ↔ (bank S i).r p=t ∧ (bank S j).r p=r := by
  rw [Board.axis_on N.axis,N.vi,N.vj]

omit [Fintype I] in
theorem body {p : R4} : P.body (S.slot i j t) p ↔ S.faceReal i j t r p := by
  rw [Pad.body,N.plane];exact and_assoc

theorem holds : P.holds (S.slot i j t) x ↔ x ∈ S.plank i j t r := by
  refine ⟨fun hx => N.terrace.actual (N.body.mp (P.real_of_int _ hx)),fun hx => ?_⟩
  exact ⟨N.site.mpr hx.2,slot_bound hx.1 hx.2.1⟩

theorem integral : P.Integral (S.slot i j t) := by
  constructor
  · intro p hp X
    obtain ⟨x,hx,h⟩ := N.terrace.top (N.body.mp hp) (extend X.n)
    exact ⟨x,N.holds.mpr hx,by rw [← X.at_int];exact add_le_add_right h _⟩
  intro p hp a ha X
  obtain ⟨x,hx,he,h⟩ := N.terrace.side (N.body.mp hp)
    (fun _ h => (N.holds.mpr h).2 a) ha (extend X.n)
  exact ⟨x,N.holds.mpr hx,he,by rw [← X.at_int];exact add_le_add_right h _⟩

end Slice

end Oda.Concrete.Smooth

