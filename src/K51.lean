import K50

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Duet
variable {P : Pad} (C : S.Duet z i j 1 2 2 1 P)
include C

theorem ask (hn : ¬S.MixedHit z i j) (hl : S.Lowest i j h k 2 1 a b x)
    (hc : P.critical (mirror z ∘ S.rail i j 2 1) (S.rail i j 1 2)
      (mirror z (S.lineRow h k a b x)))
    (hh : P.longSide (mirror z ∘ S.rail i j 2 1) (mirror z (S.lineRow h k a b x))) :
    S.Ask z i j h k a b (a*S.sl h x+b*S.sl k x) := by
  constructor
  · exact hl.2
  · obtain ⟨u,w,hu,hw,he,h₁,h₂⟩ := hh
    rw [mirror_s,line_s] at h₁ h₂
    exact ⟨z-u,C.holds.mp hu,z-w,C.holds.mp hw,fun e => he (sub_right_injective e),
      by linarith only [h₁],by linarith only [h₂]⟩
  obtain ⟨p,hp,hq,he⟩ := hc.1
  refine ⟨p,C.N.body.mp hq,?_,?_⟩
  · rintro y rfl
    obtain ⟨_,_,_,M⟩ := C.N.chart
    have hu := C.body.mp hp
    rw [← map_sub] at hu
    exact hn ⟨y,M.rail_actual C.N.nonempty (C.N.body.mp hq),M.rail_actual C.U hu⟩
  have hf (k : I) : (bank S k).r (embed z-p) = (S.D z k:ℝ) - (bank S k).r p := by
    simp only [bank_real,normal,map_sub,extend_at,D];push_cast;ring
  rw [mirror_r,line_r,hf,hf] at he
  push_cast;linarith only [he]

theorem offer (ho : S.Offer z i j h k a b (a*S.sl h x+b*S.sl k x)) :
    P.chordAt (S.rail i j 1 2) (mirror z (S.lineRow h k a b x)) := by
  obtain ⟨u,hu,w,hw,he,h₁,h₂⟩ := ho
  refine ⟨u,w,C.N.holds.mpr hu,C.N.holds.mpr hw,he,?_⟩
  simp only [mirror_s,line_s,S.sl_sub]
  constructor <;> linarith only [h₁,h₂]

end Duet

end Oda.Concrete.Smooth

