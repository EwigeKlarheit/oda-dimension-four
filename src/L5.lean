import L4

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

open scoped Pointwise

namespace Board
variable (M : S.Board v i j h k)
include M

theorem low_request (hi:S.D z i=1) (hj:S.D z j=t+s)
    (hx₀:(S.plank i j 0 t).Nonempty) (hy₀:(S.plank i j 1 s).Nonempty)
    (inC : embed z ∈ convexHull ℝ (embed '' S.plank i j 0 t) +
        (convexHull ℝ (embed '' S.plank i j 1 s)))
    (ho : ∀ v : V, ∀ h k, S.Board v i j h k → ∀ a b m : ℤ, 0≤a → 0≤b → 0<a+b →
      S.Bid z i j h k t s a b m → S.Feed z i j h k t a b m) : S.Hit z i j t s := by
  classical
  by_contra hn
  obtain ⟨u,hu⟩:=hx₀
  obtain ⟨P,h₀,h₁⟩ := M.plane u
  have C : S.PairRail z i j 0 t 1 s P :=
    ⟨⟨⟨v,h,k,M⟩,⟨u,hu⟩,h₀,h₁.symm ▸ hu.2.1,h₁.symm ▸ hu.2.2⟩,hy₀,by omega,hj⟩
  have chord (Q : S.Tile i j 1 s)
      (hc : P.critical (mirror z ∘ S.rail i j 1 s) (S.rail i j 0 t)
        (mirror z (S.rail i j 1 s Q)))
      (hh : P.longSide (mirror z ∘ S.rail i j 1 s) (mirror z (S.rail i j 1 s Q))) :
      P.chordAt (S.rail i j 0 t) (mirror z (S.rail i j 1 s Q)) := by
    obtain ⟨w,N⟩ := Q.val.1.property
    exact C.offer (ho w _ _ N _ _ _ Q.property.1 Q.property.2.1 Q.property.2.2.1
      (C.ask hn Q.property.2.2.2 hc hh))
  obtain ⟨p,hp,q,hq,he⟩ := inC
  have hp' := C.N.body.mpr ((M.rail_hull C.N.nonempty).mpr hp)
  have hq' : P.body (mirror z ∘ S.rail i j 1 s) p := C.body.mpr
    (by rw [← he,add_sub_cancel_left];exact (M.rail_hull C.U).mpr hq)
  obtain ⟨x,hx,hy⟩ := P.addition_rim _ _ C.integral C.N.integral hq' hp' chord
  exact hn ⟨x,C.N.holds.mp hy,C.holds.mp hx⟩

end Board

end Oda.Concrete.Smooth

