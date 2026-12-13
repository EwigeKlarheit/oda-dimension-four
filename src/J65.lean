import J64

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Combo
variable {P : Pad} {u s : ℤ} (C : S.Combo z i j t r u s P)
include C

theorem integral : P.Integral (mirror z ∘ S.slot i j u) := by
  refine ⟨fun _ hp X => C.top_witness hp X,?_⟩
  intro p hp a ha X
  rw [Function.comp_apply,mirror_r] at ha
  obtain ⟨y,hy,he,hf⟩ := C.U.side (C.body.mp hp) (fun _ h => slot_bound h.1 h.2.1 a)
    ha (-extend X.n)
  refine ⟨z-y,C.holds.mpr (by rwa [sub_sub_cancel]),?_,?_⟩
  · rw [Function.comp_apply,mirror_s,sub_sub_cancel];exact he
  rw [← X.at_int,map_sub]
  simp only [LinearMap.neg_apply,map_sub] at hf;unfold Row.r;rw [map_sub];linarith

theorem point :
    ∃ p, P.body (mirror z ∘ S.slot i j u) p ∧ P.body (S.slot i j t) p := by
  obtain ⟨p,hp,hq⟩ := C.N.terrace.bridge C.hd C.U C.hi C.hj
  exact ⟨p,C.body.mpr hq,C.N.body.mpr hp⟩

theorem split {x : L4} (ha : P.holds (mirror z ∘ S.slot i j u) x)
    (hb : P.holds (S.slot i j t) x) : Split V z := by
  exact ⟨x,z-x,(C.N.holds.mp hb).1,(C.holds.mp ha).1,add_sub_cancel _ _⟩

end Combo

end Oda.Concrete.Smooth

