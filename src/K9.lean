import K8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure TriCap (S : Smooth V I) (i j g h k l : I) (a b : ℤ) : Prop where
  north : ∃ w, S.Board w i l g k ∧ S.level h w=1
  east : ∃ u, S.Board u j l g k ∧ S.level h u=1
  wall (x : L4) : S.sl l x=1-S.sl h x+b*S.sl k x+a*S.sl g x

namespace Triangle
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 d')
include T

theorem stop (he : ¬ S.climb h (fun r => r=g ∨ r=k)) :
    ∃ l a b, S.TriCap i j g h k l a b := by
  obtain ⟨l,w,a,b,N,hw,hU⟩ := T.stopper_wall he
  obtain ⟨l',u,a',b',E,hu,_⟩ := T.switch.stopper_wall he
  have he' : S.level l u=0 := by
    change S.sl l u.val=0
    rw [hU,show S.sl h u.val=1 from hu,
      show S.sl k u.val=0 from E.k0,show S.sl g u.val=0 from E.h0];ring
  have neq : l ≠ j := by
    intro e
    have hw' := T.plane w.val
    rw [show S.sl h w.val=1 from hw,show S.sl k w.val=0 from N.k0,
      show S.sl g w.val=0 from N.h0,show S.sl j w.val=0 from e ▸ N.j0,
      show S.sl i w.val=0 from N.i0,mul_zero] at hw'
    omega
  exact ⟨l,a,b,⟨w,N,hw⟩,⟨u,⟨E.i0,he',E.h0,E.k0,neq.symm,E.ih,E.ik,N.jh,N.jk,E.hk⟩,hu⟩,hU⟩

end Triangle

end Oda.Concrete.Smooth

