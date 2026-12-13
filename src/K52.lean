import K51

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem duet (hz : S.Near z i j) :
    ∃ P, S.Duet z i j 1 2 2 1 P := by
  obtain ⟨x,hx,y,hy,_⟩ := M.support_sum hz 0
  obtain ⟨P,h₀,h₁⟩ := M.plane x
  exact ⟨P,⟨⟨⟨v,h,k,M⟩,⟨x,hx⟩,h₀,h₁.symm ▸ hx.2.1,h₁.symm ▸ hx.2.2⟩,
    ⟨y,hy⟩,hz.wi,hz.wj,hz.high⟩⟩

theorem request (hz : S.Near z i j)
    (ho : ∀ v : V, ∀ h k, S.Board v i j h k → ∀ a b m : ℤ, 0≤a → 0≤b → 0<a+b →
      S.Ask z i j h k a b m → S.Offer z i j h k a b m) : S.MixedHit z i j := by
  classical
  by_contra hn
  obtain ⟨P,C⟩ := M.duet hz
  have chord (Q : S.Tile i j 2 1)
      (hc : P.critical (mirror z ∘ S.rail i j 2 1) (S.rail i j 1 2)
        (mirror z (S.rail i j 2 1 Q)))
      (hh : P.longSide (mirror z ∘ S.rail i j 2 1) (mirror z (S.rail i j 2 1 Q))) :
      P.chordAt (S.rail i j 1 2) (mirror z (S.rail i j 2 1 Q)) := by
    obtain ⟨w,N⟩ := Q.val.1.property
    exact C.offer (ho w _ _ N _ _ _ Q.property.1 Q.property.2.1 Q.property.2.2.1
      (C.ask hn Q.property.2.2.2 hc hh))
  obtain ⟨p,hp,q,hq,he⟩ := M.inside_sum hz
  have hp' := C.N.body.mpr ((M.rail_hull C.N.nonempty).mpr hp)
  have hq' : P.body (mirror z ∘ S.rail i j 2 1) p := C.body.mpr
    (by rw [← he,add_sub_cancel_left];exact (M.rail_hull C.U).mpr hq)
  obtain ⟨x,hx,hy⟩ := P.addition_rim _ _ C.integral C.N.integral hq' hp' chord
  exact hn ⟨x,C.N.holds.mp hy,C.holds.mp hx⟩

end Board

end Oda.Concrete.Smooth

