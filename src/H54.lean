import H53

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem secure {T : Finset I} (G : B.Cut h T) (y : L4) (hy : A.Safe h T y) :
    (A.pad h).holds (bank S) y := by
  by_contra hx
  obtain ⟨k,hneg,hd,p,hp,hk⟩ := detect A h hy.1 hx
  obtain ⟨M,hi,hj,h₁,h₂⟩ := Cut.peak B h G k
  obtain ⟨L⟩ := go M (σ:=-1) (.inr rfl)
  have hk' := central B h h₁ h₂ L hp hk
  have ht := exceptional A B h hy hi hj h₁ h₂ L hk' hd hneg
  exact W.no_thin U L.route.independent (band B h L hk' ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).2

end Over

end Oda.Concrete.Smooth.Walls

