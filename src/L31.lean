import L30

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

namespace Track
variable {P : Pad} {q:I→ℤ} (N : S.Track i j t s P)
include N

theorem foil_meet (A:S.Mask i j t s q)
    (E:∀v:V,∀h k,S.Board v i j h k → ∃ a b,S.Pos i j h k t s a b ∧ a≤q h ∧ b≤q k) :
    ∃p,P.body (S.foil i j q) p ∧ P.body (S.rail i j t s) p:=by
  obtain ⟨_,_,_,M⟩:=N.chart
  apply P.overlap
  · rw [show {p|P.body (S.rail i j t s) p} = convexHull ℝ (embed '' S.plank i j t s) from
      Set.ext fun p=>N.body.trans (M.rail_hull N.nonempty)]
    exact ((S.plank_fin i j t s).image embed).isCompact_convexHull ℝ
  intro f
  obtain ⟨v,h,k,M,fh,fk⟩:=M.summit f
  obtain ⟨x,hx,hh,hk⟩:=N.foil_corner A M
  obtain ⟨a,b,⟨y,hy,yi,yj,yh,yk⟩,ha,hb⟩:=E _ _ _ M
  have hy':=N.holds.mpr (show y∈S.plank i j t s from ⟨hy,yi,yj⟩)
  refine ⟨x,y,hx,hy',N.steep M hy'.1 hx.1 ?_ ?_ f fh fk⟩
  · rw [Board.bank_at,yh,hh];exact_mod_cast ha
  rw [Board.bank_at,yk,hk];exact_mod_cast hb

end Track

end Oda.Concrete.Smooth

