import L29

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

omit [Fintype I] in
theorem foil_corner (A:S.Mask i j t s q) (M:S.Board v i j h k) :
    ∃ x,P.holds (S.foil i j q) x ∧ S.sl h x=q h ∧ S.sl k x=q k:=by
  obtain ⟨x,hi,hj,hh,hk,he⟩:=A _ _ _ M
  refine ⟨x,⟨N.site.mpr ⟨hi,hj⟩,fun l=>?_⟩,hh,hk⟩
  rw [foil_site];exact sub_nonneg.mpr (he l l.property)

theorem steep (M:S.Board v i j h k) {p:R4} (hp:P.on p)
    (hx:P.site x) (hh:(bank S h).r p ≤ S.sl h x) (hk:(bank S k).r p ≤ S.sl k x)
    (f:R4 →ₗ[ℝ] ℝ) (fh:f (embed (S.step v h)) ≤ 0) (fk:f (embed (S.step v k)) ≤ 0) :
    f (embed x) ≤ f p :=by
  have hi:=N.site.mp hx
  have hj:=N.plane.mp hp
  have he:=M.objective f (x:=x) (p:=p) (by rw [hj.1,hi.1]) (by rw [hj.2,hi.2])
  exact sub_nonneg.mp (he.symm ▸ add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) fh)
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hk) fk))

theorem foil_integral (A:S.Mask i j t s q) : P.Integral (S.foil i j q) :=by
  obtain ⟨_,_,_,M⟩:=N.chart
  apply P.by_support
  intro f
  obtain ⟨v,h,k,M,fh,fk⟩:=M.summit (-f)
  obtain ⟨x,hx,hh,hk⟩:=N.foil_corner A M
  refine ⟨x,hx,fun p hp=>?_⟩
  have ok (l) (hl:S.Arch i j l) : (bank S l).r p ≤ q l :=by
    have he:=hp.2 ⟨l,hl⟩
    rw [foil_value] at he
    exact sub_nonneg.mp he
  exact neg_le_neg_iff.mp (N.steep M hp.1 hx.1 (by rw [hh];exact ok _ M.arch)
    (by rw [hk];exact ok _ M.swap.arch) (-f) fh fk)

end Track

end Oda.Concrete.Smooth

