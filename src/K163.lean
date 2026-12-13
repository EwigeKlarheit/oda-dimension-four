import K162

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem flat_ray (hz:S.Near z i j) : S.FlatRay z i j := by
  intro v w h k g c d' m x F A hh
  obtain ⟨u,l,H,n,a,b,R⟩ := F.shelf
  by_contra! hs
  exact R.unjam hz (R.jam_h hz A hh hs)

theorem FlatTop.stroll_k (F:S.FlatTop v w i j h k g c d') (hz:S.Near z i j)
    (A:S.Tight z i j k m x) (hh:S.sl h x=0) (hk:S.sl k x=1) :
    S.Stroll i j k h x := by
  obtain ⟨u,l,H,n,a,b,R⟩ := F.shelf
  by_contra! hs
  exact R.unjam hz (R.jam_k hz A hh hk hs)

end Oda.Concrete.Smooth

